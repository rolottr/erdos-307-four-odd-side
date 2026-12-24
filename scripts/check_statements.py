#!/usr/bin/env python3
"""Verify statement and definition identity across Challenge.lean, Solution.lean, Erdos307/, and upstream."""
import hashlib
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXPECTED_UPSTREAM_SHA256 = "226b9308d37e2c12bcdf89e306aeb0ede3a3ef3b201d70afdb9bc9d419a0fabf"
EXPECTED_UPSTREAM_BYTES = 4899


def fail(msg):
    print(f"FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)


def read_text(rel):
    p = os.path.join(ROOT, rel)
    if not os.path.isfile(p):
        fail(f"missing file {rel}")
    with open(p, "r", encoding="utf-8") as fh:
        return fh.read()


def extract_theorem_sig(text, name):
    m = re.search(rf"^theorem {re.escape(name)}\b(.*?)\s*:=\s*by\b|^theorem {re.escape(name)}\b(.*?)\s*:=\n",
                  text, flags=re.MULTILINE | re.DOTALL)
    if not m:
        fail(f"theorem {name} not found")
    sig = m.group(1) if m.group(1) is not None else m.group(2)
    return re.sub(r"\s+", " ", sig).strip()


def extract_def_block(text, name):
    m = re.search(rf"^(def {re.escape(name)}\b.*?)(?=\n\n|\n/--|\n/-!|\ntheorem |\ndef |\nend\b)",
                  text, flags=re.MULTILINE | re.DOTALL)
    if not m:
        fail(f"def {name} not found")
    return re.sub(r"\s+", " ", m.group(1)).strip()


def main():
    up_path = os.path.join(ROOT, "upstream", "FormalConjectures-ErdosProblems-307.lean.txt")
    with open(up_path, "rb") as fh:
        up_bytes = fh.read()
    up_sha = hashlib.sha256(up_bytes).hexdigest()
    if len(up_bytes) != EXPECTED_UPSTREAM_BYTES or up_sha != EXPECTED_UPSTREAM_SHA256:
        fail(f"upstream digest mismatch: got {up_sha} ({len(up_bytes)} B), expected {EXPECTED_UPSTREAM_SHA256} ({EXPECTED_UPSTREAM_BYTES} B)")

    challenge = read_text("Challenge.lean")
    solution = read_text("Solution.lean")
    basic = read_text("Erdos307/Basic.lean")
    twotail = read_text("Erdos307/TwoTail.lean")
    upstream = up_bytes.decode("utf-8")

    # 1. Exact definition identity between Challenge.lean and Erdos307/
    for def_name, src_text, src_label in [
        ("dprod", basic, "Erdos307/Basic.lean"),
        ("csum", basic, "Erdos307/Basic.lean"),
        ("first59Primes", twotail, "Erdos307/TwoTail.lean"),
    ]:
        c_def = extract_def_block(challenge, def_name)
        s_def = extract_def_block(src_text, def_name)
        if c_def != s_def:
            fail(f"definition mismatch for {def_name}: Challenge.lean vs {src_label}")

    # 2. Exact compared theorem signature identity between Challenge.lean and Solution.lean
    with open(os.path.join(ROOT, "comparator.json"), "r", encoding="utf-8") as fh:
        comp = json.load(fh)
    names = comp.get("theorem_names", [])
    if len(names) != 15:
        fail(f"expected 15 theorems in comparator.json, found {len(names)}")
    for full in names:
        short = full.split(".")[-1]
        c_sig = extract_theorem_sig(challenge, short)
        s_sig = extract_theorem_sig(solution, short)
        if c_sig != s_sig:
            fail(f"signature mismatch for {full}:\n  Challenge: {c_sig}\n  Solution:  {s_sig}")

    # 3. Exact equation correspondence with upstream erdos_307 and erdos_307.barrier
    eq_str = "1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)"
    if eq_str not in upstream:
        fail("upstream file missing expected reciprocal-product equation")
    # 14 of the 15 compared theorems are stated with the exact upstream equation (all but twoTail_norm_character)
    eq_names = [full for full in names if eq_str in extract_theorem_sig(challenge, full.split(".")[-1])]
    if len(eq_names) != 14 or challenge.count(eq_str) < 14:
        fail(f"expected 14 compared theorems stated with the upstream equation, found {len(eq_names)} "
             f"(Challenge.lean contains the equation {challenge.count(eq_str)} times)")

    up_bar = extract_theorem_sig(upstream, "erdos_307.barrier")
    ch_bar = extract_theorem_sig(challenge, "erdos307_barrier_59")
    if up_bar != ch_bar:
        fail(f"erdos307_barrier_59 differs from upstream erdos_307.barrier:\n  upstream:  {up_bar}\n  Challenge: {ch_bar}")

    print(f"PASS: upstream SHA-256 verified ({up_sha}, {len(up_bytes)} bytes), 3 definitions identical, 15 compared theorem signatures match Challenge/Solution and upstream erdos_307.barrier.")


if __name__ == "__main__":
    main()
