"""One ancilla-free (shave) term: the in-place add a borrowed-carry PhaseProduct
node makes into a limb, and the add that undoes it after the child.

The node adds an ``a``-bit source window ``A`` into an ``a``-bit destination
window ``B`` with a carry-in ``cin`` that is a *borrowed* (dirty, arbitrary)
bit of the destination limb.  The carry out of the window is tapped (a phase on
the carry) while it is live, and the add is undone after the child, with no
carry out.

* departure: ``B += A + cin (mod 2^a)``, phase ``kap`` when ``A + B + cin >= 2^a``;
* return:    ``B -= A + cin (mod 2^a)``, no phase.

Two constructions, both correct for either value of the borrowed bit:

* :func:`cuccaro_depart` / :func:`cuccaro_return` -- Cuccaro et al. 2004 MAJ/UMA
  with the borrowed bit as the carry wire: the carry chain lives in ``A`` itself,
  so no clean qubit is used.  Departure ``2a`` Toffoli (the carry-in is not a
  known zero, so the first MAJ/UMA pair stays), return ``2(a-1)``.
* :func:`gidney_depart` / :func:`gidney_return` -- Gidney 2018 temporary ANDs
  with the borrowed bit as ``c_0``: departure ``a`` ANDs and ``a`` clean carries
  (the last is the tapped carry out), return ``a - 1`` ANDs; measured
  uncomputes cost 0 T.

The counts are measured by walking the op list, never asserted here.
"""

from __future__ import annotations

from .rsim import Circ


def _maj(C, c, b, a):
    C.cx(a, b)
    C.cx(a, c)
    C.ccx(c, b, a)


def _uma(C, c, b, a):
    C.ccx(c, b, a)
    C.cx(a, c)
    C.cx(c, b)


def cuccaro_depart(C: Circ, A, B, cin, kap):
    a = len(A)
    wire = lambda i: cin if i == 0 else A[i - 1]
    for i in range(a):
        _maj(C, wire(i), B[i], A[i])
    C.ph(A[a - 1], kap)                 # A[a-1] holds the carry out here
    for i in reversed(range(a)):
        _uma(C, wire(i), B[i], A[i])


def _cuccaro_add_nocarry(C: Circ, A, B, cin):
    """B += A + cin (mod 2^a): the top MAJ/UMA pair collapses to two CNOTs."""
    a = len(A)
    wire = lambda i: cin if i == 0 else A[i - 1]
    for i in range(a - 1):
        _maj(C, wire(i), B[i], A[i])
    C.cx(A[a - 1], B[a - 1])
    C.cx(wire(a - 1), B[a - 1])
    for i in reversed(range(a - 1)):
        _uma(C, wire(i), B[i], A[i])


def cuccaro_return(C: Circ, A, B, cin):
    """B -= A + cin, as ~(~B + A + cin): 2(a-1) Toffoli, no clean qubit."""
    for q in B:
        C.x(q)
    _cuccaro_add_nocarry(C, A, B, cin)
    for q in B:
        C.x(q)


def _gidney_add(C: Circ, A, B, cin, kap=None):
    """B += A + cin (mod 2^a) with c_0 = cin.  With ``kap`` the carry out is
    computed (a ANDs) and tapped; without it the top carry is never formed
    (a - 1 ANDs)."""
    a = len(A)
    carries = a if kap is not None else a - 1
    if carries == 0:
        C.cx(A[0], B[0])
        C.cx(cin, B[0])
        return
    c = C.alloc(carries)                # c[i] = carry into bit i+1
    prev = lambda i: cin if i == 0 else c[i - 1]
    for i in range(carries):
        C.cx(prev(i), A[i])
        C.cx(prev(i), B[i])
        C.and_(A[i], B[i], c[i])
        C.cx(prev(i), c[i])             # c[i] = MAJ(A_i, B_i, c_i)
    if kap is not None:
        C.ph(c[a - 1], kap)
    else:
        C.cx(A[a - 1], B[a - 1])        # top sum bit, no carry out
        C.cx(c[a - 2], B[a - 1])
    for i in reversed(range(carries)):
        C.cx(prev(i), c[i])
        C.andi(A[i], B[i], c[i])
        C.cx(prev(i), A[i])
        C.cx(A[i], B[i])                # B_i = B ^ A ^ c_i
    C.free(c)


def gidney_depart(C: Circ, A, B, cin, kap):
    _gidney_add(C, A, B, cin, kap)


def gidney_return(C: Circ, A, B, cin):
    for q in B:
        C.x(q)
    _gidney_add(C, A, B, cin)
    for q in B:
        C.x(q)


TERMS = {
    "cuccaro": (cuccaro_depart, cuccaro_return),
    "gidney": (gidney_depart, gidney_return),
}


def term_cost(a, adder):
    """(toffoli, and, ancilla_peak) of one term's departure plus return."""
    if a == 0:
        return (0, 0, 0)
    if adder == "gidney":
        return (0, 2 * a - 1, a)
    return (4 * a - 2, 0, 0)


def signed_leaf_node(a, c, adder="cuccaro", kap=1, cz=None):
    """One ancilla-free node whose child leaf is the ``signed_product`` shell.

    This is what a shave walk runs when the design selects the signed leaf: the
    node departs (``B += A + cin``, carry out tapped), the child runs on the
    residues ``A[:c]`` and ``B[:cz]`` (``cz = c`` unless given) *while the
    departure is live*, and the departure is undone.  The child here is the shell
    (:func:`sim.leaves.signed_shell`) instead of the ``c * cz`` phase taps of the
    plain grid leaf.

    Returns ``(Circ, A, B, cin)``; the costs are measured from the op list.
    """
    from .leaves import signed_shell

    cz = c if cz is None else cz
    C = Circ()
    A = C.alloc(a)
    B = C.alloc(a)
    cin = C.alloc(1)[0]
    C.inputs_done()
    depart, ret = TERMS[adder]
    depart(C, A, B, cin, kap)
    signed_shell(C, A[:c], B[:cz])
    ret(C, A, B, cin)
    return C, A, B, cin


def signed_leaf_node_cost(a, c, adder="cuccaro", cz=None):
    """The one-walk law for :func:`signed_leaf_node`: (T, rotations, ancilla peak).

    Node arithmetic by the adder law, the shell at ``16*c*cz`` T and ``c + cz``
    rotations, and ONE peak: the shell's ``c + 3*cz + 1`` clean qubits (rows over
    ``A[:c]``) and the adder's carries never live at the same time, so the peak
    is their MAX, not their sum.
    """
    cz = c if cz is None else cz
    tof, ands, adder_peak = term_cost(a, adder)
    shell_need = (c + 3 * cz + 1) if c and cz else 0
    return (4 * (tof + ands) + 16 * c * cz, 1 + c + cz, max(adder_peak, shell_need))
