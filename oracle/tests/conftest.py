import os
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from sim import binary  # noqa: E402


@pytest.fixture(scope="session")
def fsbin():
    try:
        return binary.binary_path()
    except binary.BinaryUnavailable as exc:
        pytest.skip(str(exc))


@pytest.fixture(scope="session")
def price(fsbin):
    cache = {}

    def _price(request, **kw):
        import json
        key = json.dumps(request, sort_keys=True)
        if key not in cache:
            cache[key] = binary.price(request, **kw)
        return cache[key]

    return _price
