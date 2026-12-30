"""Controlled phase of the load-free (constant-kickback) leaf, from the circuit.

Independent numpy statevector build of one kickback site (it does not read the
Rust pricer).  The construction modelled is the one the product prices, from the repo:
  * oracle/CIRCUITS.md:43 and :401-406: a kick is a constant add into the b-bit
    gradient (Sanders et al. 2020), b-2 Toffoli = 4(b-2) T, gradient live; the kick
    identity is "adding v multiplies the state by exp(2 pi i v / 2^b)".
  * oracle/CIRCUITS.md:433 and crates/forshor-cli/src/component.rs:156-166:
    load_free_leaf_p = b-2 ANDs per kick + one control AND per site when controlled
    (`ctrl_ands(sites)`, defined at component.rs:119), gradient register live.
  * crates/forshor-cli/src/compose/overlays.rs (load_free section): deterministic
    rounding keeps 4*(b-2) T per site with the bottom two angle bits left as exact
    Clifford Z/S, so the priced constant is a multiple of 4; each AND is a 4-T
    Gidney temporary AND (Toffoli = AND = 4 T, measured AND-dagger 0 T: CIRCUITS.md:8, :73).
The temporary-AND form with terminal S, and measured uncompute, is that construction.
A site adds a b-bit constant c into a b-qubit phase-gradient
register |phi> = 2^{-b/2} sum_k exp(-2 pi i k / 2^b) |k>, controlled on a data
qubit x (and, for a controlled site, on a second control s).  The carries are
computed with Gidney's temporary logical-AND (4 T: T|+>, CNOTs, T/T+, H, S)
and uncomputed by measurement plus a classically controlled CZ; both outcomes
are simulated.

Ideal phase of the site: x=1 -> exp(2 pi i c / 2^b); with a control s the same
phase only when s=1.

Result pinned here: the circuit as built (terminal S present) reproduces the
ideal phase exactly, for every control branch, b = 4..8 and several constants:
`global_phase: "exact"`.  No -i is present, so no phase fix is emitted.  The
algebra of the fix (S = diag(1, i) cancels ctrl(-iU); S-dagger leaves ctrl(-U))
is pinned separately for the case where a -i is ever proved.
"""
import itertools
import numpy as np
import pytest

H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
T = np.diag([1, np.exp(1j * np.pi / 4)])
TD = T.conj().T
S = np.diag([1, 1j])
SD = S.conj().T
X = np.array([[0, 1], [1, 0]], dtype=complex)


class Sim:
    def __init__(self, n, init, policy=lambda: 0):
        self.n = n
        self.policy = policy
        self.br = [(1.0, init.reshape((2,) * n))]  # list of (prob, state)

    def one(self, q, U):
        self.br = [(p, np.moveaxis(np.tensordot(U, s, axes=([1], [q])), 0, q))
                   for p, s in self.br]

    def ctrl(self, c, q, U):
        out = []
        for p, s in self.br:
            s = s.copy()
            idx = [slice(None)] * self.n
            idx[c] = 1
            sub = s[tuple(idx)]
            qq = q - (1 if q > c else 0)
            s[tuple(idx)] = np.moveaxis(np.tensordot(U, sub, axes=([1], [qq])), 0, qq)
            out.append((p, s))
        self.br = out

    def cnot(self, c, q):
        self.ctrl(c, q, X)

    def cz(self, a, b):
        self.ctrl(a, b, np.diag([1, -1]).astype(complex))

    def and_compute(self, a, b, t, with_s=True):
        """t (|0>) <- a AND b with 4 T."""
        self.one(t, H)
        self.one(t, T)
        self.cnot(a, t); self.cnot(b, t)
        self.cnot(t, a); self.cnot(t, b)
        self.one(a, TD); self.one(b, TD); self.one(t, T)
        self.cnot(t, a); self.cnot(t, b)
        self.one(t, H)
        if with_s:
            self.one(t, S)

    def and_uncompute(self, a, b, t):
        """Measure t in the X basis; CZ(a, b) on outcome 1; t returns to |0>.
        The outcome comes from `self.policy` (0, 1, or a seeded random draw);
        the unmeasured amplitude of the other outcome is the same state, so any
        outcome must give the same final vector."""
        self.one(t, H)
        (p, s), = self.br
        m = self.policy()
        idx = [slice(None)] * self.n
        idx[t] = m
        proj = np.zeros_like(s)
        idx2 = list(idx)
        idx2[t] = 0
        proj[tuple(idx2)] = s[tuple(idx)]
        nrm = np.sqrt(np.vdot(proj, proj).real)
        assert nrm > 1e-9, "measurement outcome has zero probability"
        self.br = [(p, proj / nrm)]
        if m == 1:
            self.cz(a, b)


def gradient(b):
    k = np.arange(2 ** b)
    return np.exp(-2j * np.pi * k / 2 ** b) / np.sqrt(2 ** b)


def run_site(b, c, s_in, x_in, controlled, with_s=True, policy=lambda: 0):
    """Return list of (prob, out_state_vector) and the layout."""
    n_and = b + 1
    # qubits: s, x, G[0..b-1], then the pool of AND targets
    s, x = 0, 1
    G = list(range(2, 2 + b))
    z = 2 + b  # first pool qubit
    pool = list(range(z, z + n_and))
    n = z + n_and
    init = np.zeros((2,) * n, dtype=complex)
    # |s,x> (x) |phi> (x) |0...0>
    vec = np.zeros(2 ** b, dtype=complex)
    vec[:] = gradient(b)
    # build full tensor
    base = np.zeros((2,) * n, dtype=complex)
    for k in range(2 ** b):
        bits = [(k >> j) & 1 for j in range(b)]
        idx = [0] * n
        idx[s], idx[x] = s_in, x_in
        for j in range(b):
            idx[G[j]] = bits[j]
        base[tuple(idx)] = vec[k]
    sim = Sim(n, base, policy)
    it = iter(pool)
    ands = []

    def AND(a, bq, with_s_=with_s):
        t = next(it)
        sim.and_compute(a, bq, t, with_s_)
        ands.append((a, bq, t))
        return t

    # control wire z
    if controlled:
        zt = AND(s, x)
        ctl = zt
    else:
        ctl = x
    cy = {}  # j -> qubit holding carry into bit j
    cbit = [(c >> j) & 1 for j in range(b)]
    rec = []  # per bit j: (kind, ...)
    for j in range(b - 1):
        cj = cy.get(j)
        if cbit[j]:
            if cj is None:
                cy[j + 1] = AND(G[j], ctl)
                rec.append((j, "c1_nocarry", None))
            else:
                sim.cnot(cj, G[j]); sim.cnot(cj, ctl)
                t = AND(G[j], ctl)
                sim.cnot(cj, t)
                sim.cnot(cj, G[j]); sim.cnot(cj, ctl)
                cy[j + 1] = t
                rec.append((j, "c1", cj))
        else:
            if cj is None:
                rec.append((j, "c0_nocarry", None))
            else:
                cy[j + 1] = AND(G[j], cj)
                rec.append((j, "c0", cj))
    # sum + carry uncompute, top bit first
    for j in range(b - 1, -1, -1):
        if j < b - 1 and (j + 1) in cy:
            kind, cj = [(k, q) for (jj, k, q) in rec if jj == j][0]
            t = cy[j + 1]
            a_, b_, tt = [e for e in ands if e[2] == t][0]
            if kind == "c1_nocarry":
                sim.and_uncompute(G[j], ctl, t)
            elif kind == "c1":
                sim.cnot(cj, t)
                sim.cnot(cj, G[j]); sim.cnot(cj, ctl)
                sim.and_uncompute(G[j], ctl, t)
                sim.cnot(cj, G[j]); sim.cnot(cj, ctl)
            else:
                sim.and_uncompute(G[j], cj, t)
        if cbit[j]:
            sim.cnot(ctl, G[j])
        if j in cy:
            sim.cnot(cy[j], G[j])
    if controlled:
        sim.and_uncompute(s, x, zt)
    sim.and_count = len(ands)
    return sim, (s, x, n), base


def policies():
    rng = np.random.default_rng(7)
    return [lambda: 0, lambda: 1, lambda: int(rng.integers(2))]


def site_phases(b, c, controlled, with_s=True):
    """Per input (s,x): the set of branch phases <in|out> (all branch states
    must be the input times one phase)."""
    res = {}
    for s_in, x_in in itertools.product((0, 1), repeat=2):
        if not controlled and s_in:
            continue
        ph = []
        for pol in policies():
            sim, _, base = run_site(b, c, s_in, x_in, controlled, with_s, pol)
            (_, st), = sim.br
            ov = np.vdot(base, st)
            assert abs(abs(ov) - 1) < 1e-9, (b, c, s_in, x_in, ov)
            assert np.allclose(st, ov * base, atol=1e-9)
            ph.append(ov)
        res[(s_in, x_in)] = ph
    return res


CONSTS = {4: [1, 3, 5, 6, 11], 5: [1, 7, 13, 31], 6: [5, 21, 45], 7: [3, 77], 8: [1, 85, 201]}


@pytest.mark.parametrize("b", [4, 5, 6, 7, 8])
@pytest.mark.parametrize("controlled", [False, True])
def test_controlled_kickback_phase(b, controlled):
    """ctrl(kickback) equals ctrl(ideal phase) exactly: global phase is exact."""
    for c in CONSTS[b]:
        om = np.exp(2j * np.pi * c / 2 ** b)
        for (s_in, x_in), ph in site_phases(b, c, controlled).items():
            want = om if (x_in and (s_in or not controlled)) else 1
            for v in ph:
                assert abs(v - want) < 1e-9, (b, c, controlled, s_in, x_in, v, want)


@pytest.mark.parametrize("b", [4, 6])
def test_and_without_terminal_s_is_not_a_phase_fixable(b):
    """Dropping the AND's terminal S breaks the measured uncompute: the output is
    not the input times a phase at all (|overlap| < 1), so no S on the control
    could repair it.  The circuit costed for the leaf keeps the S, which is what
    makes the global phase exact."""
    c = CONSTS[b][0]
    sim, _, base = run_site(b, c, 1, 1, True, with_s=False)
    assert any(abs(np.vdot(base, st)) < 1 - 1e-6 for _, st in sim.br)


def test_s_cancels_minus_i_and_s_dagger_does_not():
    """Algebra on the control: S * ctrl(-iU) = ctrl(U); S-dagger * ctrl(-iU) = ctrl(-U)."""
    for u in (1, np.exp(0.7j), -1j):
        ctrlU = np.diag([1, u])
        c_mi = np.diag([1, -1j * u])
        # S on the control acts on the |1> branch only
        assert np.allclose(S @ c_mi, ctrlU)
        assert np.allclose(SD @ c_mi, np.diag([1, -u]))
        assert not np.allclose(SD @ c_mi, ctrlU)


@pytest.mark.parametrize("b", [4, 5, 6, 7, 8])
def test_priced_constants_use_at_most_b_minus_2_kick_ands(b):
    """The priced kick constant is a multiple of 4 (bottom two bits are exact Clifford
    Z/S), and then the carry chain needs at most b-2 temporary ANDs, plus the one
    control AND of a controlled site: the b-2 (+1) the pricer charges."""
    for c in range(4, 2 ** b, 4):
        for controlled in (False, True):
            sim, _, _ = run_site(b, c, 1, 1, controlled)
            assert sim.and_count <= (b - 2) + (1 if controlled else 0), (b, c, controlled, sim.and_count)
