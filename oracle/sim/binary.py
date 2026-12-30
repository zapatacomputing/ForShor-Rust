"""Driver for the ForShor-Rust pricing binary.

The binary reads one JSON request on stdin and writes one JSON reply on stdout.
The oracle only ever *asks it for a price*; no circuit information flows the other way.

``FORSHOR_BIN`` selects the binary.  When it is unset the pytest fixtures skip with a
clear message instead of failing.
"""

from __future__ import annotations

import json
import os
import subprocess


class BinaryUnavailable(RuntimeError):
    pass


def binary_path():
    p = os.environ.get("FORSHOR_BIN")
    if not p:
        raise BinaryUnavailable(
            "FORSHOR_BIN is not set: point it at a built `forshor` binary, e.g.\n"
            "  FORSHOR_BIN=/path/to/out/forshor python3 -m pytest oracle/tests -q"
        )
    if not os.path.exists(p):
        raise BinaryUnavailable(f"FORSHOR_BIN={p} does not exist")
    return p


def price(request, timeout=600, clean=True):
    """Send one request, return the parsed reply (never raises on a refusal)."""
    args = [binary_path()] + (["--clean"] if clean else [])
    raw = (json.dumps(request, separators=(",", ":")) + "\n").encode()
    proc = subprocess.run(args, input=raw, capture_output=True, timeout=timeout)
    out = proc.stdout.decode().strip()
    if not out:
        return {"ok": False, "error": "no_output", "stderr": proc.stderr.decode()[:400],
                "returncode": proc.returncode}
    try:
        return json.loads(out.splitlines()[-1])
    except json.JSONDecodeError:
        return {"ok": False, "error": "unparsable_output", "stdout": out[:400],
                "stderr": proc.stderr.decode()[:400]}


def ok(reply):
    return bool(reply.get("ok", True)) and "error" not in reply


def component(**kw):
    """Build a request for the component probe board."""
    req = {"board": "component"}
    req.update(kw)
    return req


def require_component(reply, fields=("toffoli", "and", "rotations", "ancilla_peak")):
    """Return the component reply's counts, or raise a clear message if the board/field
    is missing -- a missing probe board must read as a failed check, not a crash."""
    if not isinstance(reply, dict):
        raise AssertionError(f"component probe: reply is not an object: {reply!r}")
    if not reply.get("ok", False):
        raise AssertionError(
            "component probe board not available or refused the request: "
            f"{json.dumps(reply)[:400]}")
    missing = [f for f in fields if f not in reply]
    if missing:
        raise AssertionError(
            f"component probe reply is missing {missing}; got keys {sorted(reply)}")
    out = {f: reply[f] for f in fields}
    # Bare T gates (a load-free site's eighth turns) are reported beside the ANDs; the
    # tests compare that total with the circuit's own count.
    out["t_gates"] = int(reply.get("t_gates", 0))
    out["T"] = 4 * (int(reply["toffoli"]) + int(reply["and"])) + out["t_gates"]
    out["circuit"] = reply.get("circuit", "<none declared>")
    return out
