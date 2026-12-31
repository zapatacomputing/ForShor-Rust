"""Instance-agnostic pricing of `selective_kick` and `catalytic` via the canonical board instance,
and `--hosted-rules` refusal of custom transform instances (`transform_instance_not_board`).
"""

import json
import math
import subprocess


BOARD_MODULUS_HEX = (
    "9d07bee21f9556cc2f65685c896c833c653dd8ac68daaab5853b54bf62e92cfb"
    "22f65a2a989b5427d7af795a40cba79e4539567cc010e3505e0b0c8ebbc967ea"
    "e5e507739c1b22467f8525138aa97cd11273714b1bcd311a4df3c63d6eb0e5f7"
    "f775d2541d70f52c55beda6d11057c8d75116b5ad29503b9270e159039430dff"
    "546cf9f6fa33e4698b4b7ef9313cdfec29caae7a8d165eb03bdda329ea985a9c"
    "47ca4b8eb03e7b7c3d68799ec6f98f7651f8d501c9327208e95229cd0863604a"
    "4ce866c4d447fb9b5f3beb5bea23c781e37b48c27b2db088106d178b65c5be69"
    "ead57085a37e0d4c6dc89279211de5b98ee2c9eee8a09a82c74e6093c9a2f51b"
)

BOARD_BASE_HEX = (
    "448cafb4216627dd0f8d0faefa43d318a85e1a2fd5cde418b2052b0e0f640387"
    "0ca485430b71dfdf6d661b2c1e4ae7ae1c22139122ef21610462725b06858fe0"
    "3450b6b7a8f84bb7a635a281be99bc18ce175155466575453d546bb4b854a038"
    "a082e11930103f444de39aa635af8fb82eed13834c291a64502e603c6ad64ac9"
    "6f35e7f2ef8cc738bcba4e131b17ccaa083de33288625bb3e08b21476dea2002"
    "6dcdda79134194545a522203d4b13ee097c8d50f95af5769ac3067d8fecb8b43"
    "04860ffbc8984fd34eb15893f2b187ce7a7e245b574a0d010e36128421f12d80"
    "2b63f5f10144ac9506b13f3ae520bbcf4b2b564137a2636079ba188077494d7c"
)


def _board_modulus_for_n(n_bits: int) -> int:
    board = int(BOARD_MODULUS_HEX, 16)
    if n_bits == 2048:
        return board
    value = 0
    have = 0
    while have < n_bits:
        take = min(n_bits - have, 2048)
        value = (value << take) | (board >> (2048 - take))
        have += take
    return value | 1


def _board_base(n_bits: int) -> int:
    board = int(BOARD_BASE_HEX, 16)
    if n_bits == 2048:
        return board
    modulus = _board_modulus_for_n(n_bits)
    target = max(0, n_bits - 1)
    value = 0
    have = 0
    while have < target:
        take = min(target - have, 2048)
        value = (value << take) | (board >> (2048 - take))
        have += take
    if value < 2:
        value = 2
    if value >= modulus:
        value %= modulus
        if value < 2:
            value = 2
    while math.gcd(value, modulus) != 1:
        value += 1
        if value >= modulus:
            value = 2
    return value


def _run(fsbin, args, req):
    raw = (json.dumps(req, separators=(",", ":")) + "\n").encode()
    proc = subprocess.run([str(fsbin), *args], input=raw, capture_output=True, check=True, timeout=600)
    return json.loads(proc.stdout.decode().strip().splitlines()[-1])


def _compose_kick_step1_step5(n_bits: int, modulus: int, base: int) -> dict:
    return {
        "board": "compose",
        "contract_version": 1,
        "readout": "semiclassical",
        "power_order": "descending",
        "modules": {
            "m": {
                "mode": "PhaseProduct",
                "exact_widths": True,
                "scratch_negation": False,
                "overflow": "grow",
                "bands": [
                    {
                        "threshold": 40,
                        "k": 3,
                        "points": [[False, 0], [False, -1], [False, 1], [False, -2], [False, 2]],
                        "ops": [
                            [4, 0], [3, 0, 1, 1, 0], [3, 0, 2, 0, 0], [4, 0], [3, 0, 2, 1, 0],
                            [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [3, 0, 2, 0, 0], [4, 0], [3, 0, 2, 1, 0],
                            [3, 0, 1, 1, 0], [3, 0, 1, 1, 1], [3, 0, 2, 0, 2], [4, 0], [3, 0, 2, 1, 2],
                            [3, 0, 1, 0, 1], [3, 0, 1, 0, 1], [3, 0, 2, 0, 2], [4, 0], [3, 0, 2, 1, 2],
                            [3, 0, 1, 1, 1],
                        ],
                    },
                    {
                        "threshold": 18,
                        "k": 2,
                        "points": [[False, 0], [False, -1], [False, 1]],
                        "ops": [
                            [4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1],
                            [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0], [3, 0, 1, 1, 0],
                        ],
                    },
                ],
            }
        },
        "use": {"default": "m"},
        "sizes": [{"n": n_bits, "work": n_bits + 299, "rounds": 2 * n_bits}],
        "transforms": {
            "modulus": str(modulus),
            "base": str(base),
            "selective_kick": {
                "step1": {"max_gradient_bits": 24},
                "step5": {"max_gradient_bits": 24},
            },
        },
    }


def _extract_summary(reply: dict) -> tuple:
    assert reply.get("ok") is True, reply
    inst = reply["evaluations"][0]["instances"][0]
    charges = inst["charges"]
    price = inst["price"]
    t_val = price.get("T") if "T" in price else price["T_model"]
    return (
        inst["Q_live"],
        charges["base_T"],
        charges["rotations"],
        t_val,
    )


def test_selective_kick_step1_step5_instance_agnostic_pricing(fsbin):
    for n_bits in (2048, 128):
        pinned_n = _board_modulus_for_n(n_bits)
        pinned_a = _board_base(n_bits)

        mer_n = (1 << n_bits) - 1
        order2_a = 1 << (n_bits // 2)
        assert (order2_a * order2_a) % mer_n == 1

        rand_n = (1 << (n_bits - 1)) | (0x5A3C9E71D2B4F609 << max(0, n_bits - 66)) | 5
        rand_a = 17
        while math.gcd(rand_a, rand_n) != 1:
            rand_a += 2

        s_pinned = _extract_summary(_run(fsbin, ["--clean"], _compose_kick_step1_step5(n_bits, pinned_n, pinned_a)))
        s_order2 = _extract_summary(_run(fsbin, ["--clean"], _compose_kick_step1_step5(n_bits, mer_n, order2_a)))
        s_random = _extract_summary(_run(fsbin, ["--clean"], _compose_kick_step1_step5(n_bits, rand_n, rand_a)))

        assert s_pinned == s_order2 == s_random, (n_bits, s_pinned, s_order2, s_random)


def test_hosted_rules_refuses_non_board_transform_instance(fsbin):
    pinned_n = _board_modulus_for_n(2048)
    pinned_a = _board_base(2048)
    mer_n = (1 << 2048) - 1
    order2_a = 1 << 1024

    # Pinned 2048-bit instance is accepted under --hosted-rules
    ok_pinned = _run(fsbin, ["--clean", "--hosted-rules"], _compose_kick_step1_step5(2048, pinned_n, pinned_a))
    assert ok_pinned.get("ok") is True, ok_pinned

    # Omitting transforms (or omitting modulus/base from transforms) is not refused with transform_instance_not_board
    req_no_transforms = _compose_kick_step1_step5(2048, pinned_n, pinned_a)
    req_no_transforms.pop("transforms")
    ok_plain = _run(fsbin, ["--clean", "--hosted-rules"], req_no_transforms)
    assert ok_plain.get("ok") is True, ok_plain

    # Supplying N = 2^2048 - 1 is refused with transform_instance_not_board
    bad_n = _run(fsbin, ["--clean", "--hosted-rules"], _compose_kick_step1_step5(2048, mer_n, pinned_a))
    assert bad_n.get("ok") is False and bad_n.get("reason") == "transform_instance_not_board", bad_n

    # Supplying base = 2^1024 is refused with transform_instance_not_board
    bad_a = _run(fsbin, ["--clean", "--hosted-rules"], _compose_kick_step1_step5(2048, pinned_n, order2_a))
    assert bad_a.get("ok") is False and bad_a.get("reason") == "transform_instance_not_board", bad_a

    # Supplying bases in transforms is refused with transform_instance_not_board
    req_bases = _compose_kick_step1_step5(2048, pinned_n, pinned_a)
    req_bases["transforms"].pop("base")
    req_bases["transforms"]["bases"] = [{"base": str(pinned_a), "width": 4096, "invert": False}]
    bad_bases = _run(fsbin, ["--clean", "--hosted-rules"], req_bases)
    assert bad_bases.get("ok") is False and bad_bases.get("reason") == "transform_instance_not_board", bad_bases
