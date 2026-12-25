#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
diag() { grep -E "warning:|error:" "$1" || true; }
nodiag() { grep -vE "declaration uses .sorry." || true; }

echo "== 1. statement and definition identity (Challenge.lean, Solution.lean, Erdos307/, upstream)"
python3 -I -B scripts/check_statements.py

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching the Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== 2. elaborating Challenge.lean (exactly 22 deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
[ "$rc" -eq 0 ] || { cat "$tmp/challenge.log"; fail "Challenge.lean did not elaborate (exit $rc)"; }
n_sorry="$(grep -cE 'declaration uses .sorry.' "$tmp/challenge.log" || true)"
[ "$n_sorry" -eq 22 ] || { cat "$tmp/challenge.log"; fail "expected 22 sorry warnings in Challenge.lean, found $n_sorry"; }
if diag "$tmp/challenge.log" | nodiag | grep -q .; then
  diag "$tmp/challenge.log" | nodiag; fail "unexpected diagnostics in Challenge.lean"
fi
echo "PASS: Challenge.lean elaborates with exactly the 22 statement holes"

echo "== 3. building the proof modules and Solution.lean (zero warnings allowed)"
for mod in Erdos307.Basic Erdos307.PrimeBounds Erdos307.FourOddSide Erdos307.TwoTail Erdos307.Main Erdos307.Witnesses Erdos307.OddSidesLemmas Erdos307.OddSidesData Erdos307.OddSidesTablesR3 Erdos307.OddSidesTablesR57 Erdos307.OddSides Erdos307.AllOddUniformData Erdos307.AllOddUniformTables Erdos307.AllOddUniform Erdos307 Solution; do
  rc=0
  LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build "$mod" > "$tmp/build_$mod.log" 2>&1 || rc=$?
  [ "$rc" -eq 0 ] || { cat "$tmp/build_$mod.log"; fail "lake build $mod (exit $rc)"; }
  if diag "$tmp/build_$mod.log" | grep -q .; then cat "$tmp/build_$mod.log"; fail "diagnostics in lake build $mod"; fi
done
echo "PASS: 16 modules build with zero warnings"

echo "== 4. Lean 4 gate (source scan, build, pinned packages, leanchecker kernel replay, out-of-band axiom audit)"
python3 -B scripts/lean_gate.py \
  --root "$PWD" \
  --timeout 900 \
  --module "Erdos307" \
  --module "Solution" \
  --theorem "Erdos307.erdos307_four_odd_side_ge_145" \
  --theorem "Erdos307.erdos307_four_odd_side_ge_145_symm" \
  --theorem "Erdos307.erdos307_mod4_law" \
  --theorem "Erdos307.twoTail_norm_character" \
  --theorem "Erdos307.erdos307_twoTail_mod4_exclusion" \
  --theorem "Erdos307.erdos307_twoTail_b1_mod4_ne_three" \
  --theorem "Erdos307.erdos307_first59_twoTail_impossible" \
  --theorem "Erdos307.erdos307_barrier_59" \
  --theorem "Erdos307.erdos307_odd_side_forces_all_odd" \
    --theorem "Erdos307.erdos307_odd_side_le_three_ge_5763" \
    --theorem "Erdos307.erdos307_odd_side_le_five_ge_1802" \
    --theorem "Erdos307.erdos307_odd_side_le_seven_ge_1437" \
    --theorem "Erdos307.erdos307_odd_side_le_three_ge_5763_symm" \
    --theorem "Erdos307.erdos307_odd_side_le_five_ge_1802_symm" \
    --theorem "Erdos307.erdos307_odd_side_le_seven_ge_1437_symm" \
  --theorem "Erdos307.witness_coprime_1_5" \
  --theorem "Erdos307.witness_coprime_1_41" \
  --theorem "Erdos307.witness_primes_half_eq" \
  --theorem "Erdos307.witness_four_odd_hypotheses" \
  --theorem "Erdos307.witness_twoTail_core_hypotheses" \
  --theorem "Erdos307.witness_checkCovers_positive" \
  --theorem "Erdos307.witness_checkCovers_negative" \
  --theorem "Erdos307.OddSides.witness_cover_K5_positive" \
  --theorem "Erdos307.OddSides.witness_cover_K5_negative" \
  --theorem "Erdos307.OddSides.witness_add_one_div_strict" \
  --theorem "Erdos307.OddSides.witness_odd_side_hypotheses" \
  --theorem "Erdos307.OddSides.witness_K_prefixes" \
  --theorem "Erdos307.OddSides.witness_isPrimeBy_controls" \
  --theorem "Erdos307.OddSides.witness_isPrimeBy_limit" \
  --theorem "Erdos307.OddSides.witness_cover_K5_negative_factor" \
  --theorem "Erdos307.erdos307_all_odd_cards_and_floor" \
  --theorem "Erdos307.erdos307_all_odd_smaller_side_ge_11" \
  --theorem "Erdos307.erdos307_all_odd_smaller_side" \
  --theorem "Erdos307.erdos307_all_odd_smaller_side_symm" \
  --theorem "Erdos307.erdos307_odd_side_nine" \
  --theorem "Erdos307.erdos307_odd_side_uniform" \
  --theorem "Erdos307.erdos307_odd_side_uniform_symm" \
  --theorem "Erdos307.AllOddUniform.witness_two_breaks_threshold" \
  --theorem "Erdos307.AllOddUniform.witness_k11_unbounded" \
  --theorem "Erdos307.AllOddUniform.two_lt_S_odd_1412" \
  --theorem "Erdos307.AllOddUniform.witness_side_hypotheses" \
  --theorem "Erdos307.AllOddUniform.prime_le_957" \
  --theorem "Erdos307.AllOddUniform.not_nine_smaller" \
  --theorem "Erdos307.AllOddUniform.cofactor_lt" \
  --theorem "Erdos307.AllOddUniform.K8_table" \
  --theorem "Erdos307.AllOddUniform.R1411_mass" \
  --theorem "Erdos307.AllOddUniform.R1412_mass" \
  --theorem "Erdos307.AllOddUniform.witness_prefixes"

echo "== 5. independent exact-arithmetic Python verifiers and self-tests"
python3 -O checks/verify_307.py
python3 -O checks/verify_307.py --self-test
rc=0
python3 -O checks/verify_307.py --planted-fail > /dev/null 2>&1 || rc=$?
[ "$rc" -eq 10 ] || fail "verify_307.py --planted-fail expected exit 10, got $rc"
echo "PASS: verify_307.py main, --self-test, and --planted-fail (exit 10)"
python3 -O checks/verify_odd_sides.py
python3 -O checks/verify_odd_sides.py --self-test
rc=0
python3 -O checks/verify_odd_sides.py --plant N_MINUS_ONE > /dev/null 2>&1 || rc=$?
[ "$rc" -eq 10 ] || fail "verify_odd_sides.py --plant N_MINUS_ONE expected exit 10, got $rc"
echo "PASS: verify_odd_sides.py main, --self-test, and --plant N_MINUS_ONE (exit 10)"
python3 -O checks/verify_all_odd_uniform.py --lean-data Erdos307/AllOddUniformData.lean
python3 -O checks/verify_all_odd_uniform.py --self-test
rc=0
python3 -O checks/verify_all_odd_uniform.py --plant BOUND_958 > /dev/null 2>&1 || rc=$?
[ "$rc" -eq 10 ] || fail "verify_all_odd_uniform.py --plant BOUND_958 expected exit 10, got $rc"
echo "PASS: verify_all_odd_uniform.py main (with the Lean data replay), --self-test, and --plant BOUND_958 (exit 10)"

echo "== 6. SHA256SUMS integrity check"
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS
else
  shasum -a 256 -c SHA256SUMS
fi
echo "ALL VERIFICATION STAGES PASSED"
