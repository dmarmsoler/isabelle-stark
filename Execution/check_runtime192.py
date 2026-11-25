#!/usr/bin/env python3
"""Independent integer/hashlib checks for the fixed prime-field interpretation."""

import hashlib
import json
import pathlib
import re
import sys

from check_runtime import uleb128

P = 3531942672373065915328229302366199208109272268385770536961


def main():
    generated = pathlib.Path(sys.argv[1]).read_text()
    log = pathlib.Path(sys.argv[2])
    output = log.read_text()
    forbidden = re.search(
        r"\b(?:dist_\w*|hash_default|lift_dist|enum_\w*|Eps|Hilbert_Choice|field_generator_192|"
        r"HashMap|hash_map|run_ro|run_prob|run_cached|run_fixed|cache_step)\b"
        r"|\bfun\s+(?:lift|die)\b", generated
    )
    if forbidden:
        raise AssertionError(f"Unsupported generated dependency: {forbidden.group()}")
    for required in ("run_det", "sha256", "binary_power",
                     "card_UNIV_field_index_192", str(P)):
        assert required.lower() in generated.lower(), f"Missing dependency: {required}"
    assert re.search(r"card_UNIV_field_index_192\w*[^;]*Phantom field_cardinality_192", generated)

    field_bytes = lambda x: list(x.to_bytes(24, "big"))
    prefix = list(b"STARK-EXEC-PRIME-v1:") + uleb128(P)
    payloads = [[0] + field_bytes(x) for x in (0, 1, 256, P - 1)]
    payloads += [[tag] + field_bytes(1) + field_bytes(2) for tag in (1, 2)]
    payloads += [[3] + field_bytes(3)]
    payloads += [[tag] + uleb128(counter) + field_bytes(4)
                 for counter in (0, 127, 128, 16383, 16384, 2**70)
                 for tag in (4, 5, 6, 7)]
    expected = [prefix + payload for payload in payloads]
    trace = [2]
    for _ in range(31):
        trace.append(trace[-1] ** 2 % P)
    assert trace[-1] == pow(2, 2**31, P)
    encodings, arithmetic, times = [], [], {}
    parameters = actual_trace = proof = pilot = None
    for line in output.splitlines():
        if line.startswith("HASH192 "):
            encoded, digest = line[8:].rsplit(" ", 1)
            encoded = json.loads(encoded)
            assert int(digest) == int.from_bytes(hashlib.sha256(bytes(encoded)).digest(), "big")
            encodings.append(encoded)
        elif line.startswith("ARITH "):
            args, result = map(json.loads, line[6:].split(" "))
            a, b = (x % P for x in args)
            inv_a = pow(a, -1, P) if a else 0
            inv_b = pow(b, -1, P) if b else 0
            assert result == [a, b, (a+b) % P, (a-b) % P, a*b % P,
                              inv_a, a*inv_b % P, pow(a, 12345, P)]
            arithmetic.append(args)
        elif line.startswith("TRACE "):
            actual_trace = json.loads(line[6:])
        elif line.startswith("PARAMETERS "):
            parameters = json.loads(line[11:])
        elif line.startswith("PROOF192 "):
            proof = json.loads(line[9:])
        elif line.startswith("PILOT192 "):
            pilot = int(line[9:])
        elif line.startswith("TIME "):
            _, name, seconds = line.split()
            times[name] = float(seconds)
    assert encodings == expected, "Constructor encoding mismatch"
    assert len(set(map(bytes, encodings))) == len(encodings), "Encoding collision"
    assert len(arithmetic) == 5, "Missing arithmetic cases"
    assert actual_trace == trace, "Repeated-squaring trace mismatch"
    assert parameters == [P, 2, 32, 4, 8, trace[-1]], "Workload parameters mismatch"
    assert pilot == int.from_bytes(hashlib.sha256(bytes(prefix + [0] + field_bytes(2))).digest(), "big") % P
    assert proof and all(type(x) is int and 0 <= x < P for x in proof)
    fixture = pathlib.Path(__file__).with_name("fixtures") / "prime192-transcript.json"
    assert proof == json.loads(fixture.read_text()), "192-bit transcript fixture changed"
    assert "PASS: 192-bit deterministic STARK execution checks" in output
    assert set(times) == {"load_and_precompute", "prover", "verifier", "repeated_prover"}
    log.with_suffix(".transcript.json").write_text(json.dumps(proof) + "\n")
    print(f"Prime field: p={P}; start=2; trace=32; scale=4; queries=8")
    print(f"Endpoint: {trace[-1]}")
    print(f"Transcript: {len(proof)} field elements; independent verification: true")
    for name, seconds in times.items():
        print(f"{name}: {seconds:.3f}s")
    print(f"PASS: {len(encodings)} encoding/SHA-256 comparisons, arithmetic, trace and dependency audits")
    print("PASS: 192-bit deterministic STARK execution checks")


if __name__ == "__main__":
    main()
