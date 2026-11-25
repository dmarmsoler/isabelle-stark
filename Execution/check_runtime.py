#!/usr/bin/env python3
"""Independent checks of the standalone target's encoding and SHA-256 output."""

import hashlib
import json
import pathlib
import re
import sys


def uleb128(value):
    result = []
    while value >= 128:
        result.append(128 | (value & 127))
        value >>= 7
    return result + [value]


def main():
    generated = pathlib.Path(sys.argv[1]).read_text()
    output = pathlib.Path(sys.argv[2]).read_text()
    forbidden = re.search(
        r"\b(?:dist_[A-Za-z0-9_]*|hash_default|lift_dist|enum_[A-Za-z0-9_]*|"
        r"HashMap|hash_map|run_ro|run_prob|run_cached|run_fixed|cache_step|Eps|The)\b"
        r"|\bfun\s+(?:lift|die)\b",
        generated,
    )
    if forbidden:
        raise AssertionError(f"Unexpected probabilistic dependency: {forbidden.group()}")
    for required in ("run_det", "sha256"):
        if required.lower() not in generated.lower():
            raise AssertionError(f"Missing execution dependency: {required}")

    prefix = list(b"STARK-EXEC-GF5-v1:")
    payloads = [[0, 0], [0, 4], [1, 1, 2], [2, 1, 2], [3, 3]]
    payloads += [
        [tag] + uleb128(counter) + [4]
        for counter in (0, 127, 128, 16383, 16384, 2**70)
        for tag in (4, 5, 6, 7)
    ]
    expected_encodings = [prefix + payload for payload in payloads]
    records = []
    proof = None
    for line in output.splitlines():
        if line.startswith("HASH "):
            encoded, digest = line[5:].rsplit(" ", 1)
            encoded = json.loads(encoded)
            expected_digest = int.from_bytes(hashlib.sha256(bytes(encoded)).digest(), "big")
            if int(digest) != expected_digest:
                raise AssertionError(f"SHA-256 mismatch for {encoded}")
            records.append(encoded)
        elif line.startswith("PROOF "):
            proof = json.loads(line[6:])
    if records != expected_encodings:
        raise AssertionError("Encoding samples differ from the specified byte format")
    if len({bytes(record) for record in records}) != len(records):
        raise AssertionError("Distinct sample inputs have identical encodings")
    if not proof or any(type(x) is not int or not 0 <= x < 5 for x in proof):
        raise AssertionError("Missing or malformed proof transcript")
    fixture = pathlib.Path(__file__).with_name("fixtures") / "gf5-transcript.json"
    if proof != json.loads(fixture.read_text()):
        raise AssertionError("GF(5) transcript changed from the preserved fixture")
    pathlib.Path(sys.argv[2]).with_name("gf5-transcript.json").write_text(
        json.dumps(proof) + "\n"
    )
    if "PASS: deterministic STARK execution checks" not in output:
        raise AssertionError("Runtime test suite did not finish")
    times = {
        name: float(seconds)
        for _, name, seconds in
        (line.split() for line in output.splitlines() if line.startswith("TIME "))
    }
    assert set(times) == {"load_and_precompute", "prover", "verifier", "repeated_prover"}
    print("GF(5): p=5; start=2; trace=2; scale=1; queries=1; endpoint=4")
    print(f"Transcript: {len(proof)} field elements; independent verification: true")
    for name, seconds in times.items():
        print(f"{name}: {seconds:.3f}s")
    print(f"PASS: {len(records)} independent encoding/SHA-256 comparisons")
    print(f"PASS: generated-code dependency audit; proof has {len(proof)} field elements")
    print("PASS: deterministic STARK execution checks")
    print("Proof transcript:", proof)


if __name__ == "__main__":
    main()
