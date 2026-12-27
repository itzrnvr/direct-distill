#!/bin/sh
# Verify from this directory or an unpacked copy of the source archive.
set -eu
cd "$(dirname "$0")"

if [ -x .tools/lean/bin/lean ]; then
  PATH="$PWD/.tools/lean/bin:$PATH"
  export PATH
fi
: "${LEAN_NUM_THREADS:=2}"
export LEAN_NUM_THREADS

command -v lake >/dev/null || {
  echo 'Install Lean with elan, then run this command again.' >&2
  exit 1
}
lean --version
lake --version
if [ ! -d .lake/packages/mathlib ]; then
  lake exe cache get
fi

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
# This is deliberately a conservative scan of project source, including comments.
if grep -En '(^|[^_[:alnum:]])(sorry|admit|axiom|sorryAx|unsafe|native_decide|implemented_by|extern|opaque)([^_[:alnum:]]|$)' Curvature.lean Curvature/*.lean; then
  echo 'Unexpected proof escape or primitive declaration in project source.' >&2
  exit 1
fi
lake build Curvature > "$scratch/build.log" 2>&1 || { cat "$scratch/build.log"; exit 1; }
if grep -E '^warning: Curvature|^error:' "$scratch/build.log"; then
  echo 'The project produced a warning or an error.' >&2
  exit 1
fi
tail -n 1 "$scratch/build.log"
lake env lean -DwarningAsError=true Curvature.lean > "$scratch/axioms" 2>&1 ||
  { cat "$scratch/axioms"; exit 1; }
cat "$scratch/axioms"
expected=$(grep -c '^#print axioms ' Curvature.lean)
actual=$(grep -c 'depends on axioms:' "$scratch/axioms")
test "$expected" -eq "$actual"
if grep 'depends on axioms:' "$scratch/axioms" | grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]'; then
  echo 'An unexpected axiom was reported.' >&2
  exit 1
fi
grep -q "'Curvature.main_theorem' depends on axioms:" "$scratch/axioms"
printf 'Passed %s axiom checks.\n' "$actual"
# Re-check the transitive dependencies of every named theorem, including helpers.
{
  printf 'module\nimport Curvature\n'
  awk '
    FNR == 1 { ns = ""; comment = 0 }
    /^\/-/ { comment = 1 }
    comment { if (/-\//) comment = 0; next }
    /^namespace / { ns = $2 }
    /^end / { ns = "" }
    /^theorem / && ns != "" { print "#print axioms " ns "." $2 }
  ' Curvature.lean Curvature/*.lean
} > "$scratch/Audit.lean"
lake env lean -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit" 2>&1 ||
  { cat "$scratch/audit"; exit 1; }
theorems=$(grep -c '^#print axioms' "$scratch/Audit.lean")
checked=$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$scratch/audit")
test "$checked" -eq "$theorems"
if grep 'depends on axioms:' "$scratch/audit" |
    grep -Ev 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
  echo 'Found a theorem depending on an unapproved axiom.' >&2
  exit 1
fi
printf 'Audited all %s named theorems.\n' "$theorems"
# Recheck project declarations from their imported environments in Lean's kernel.
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Curvature > "$scratch/kernel" 2>&1 ||
  { cat "$scratch/kernel"; exit 1; }
cat "$scratch/kernel"
for source in Curvature.lean Curvature/*.lean; do
  mod=$(printf '%s' "${source%.lean}" | tr / .)
  grep -Fxq "replaying $mod" "$scratch/kernel" ||
    { echo "Missing kernel replay for $mod" >&2; exit 1; }
done
echo 'All project modules passed kernel replay.'
if [ "${1:-}" = --python ]; then
  if [ -z "${PYTHON:-}" ]; then
    for candidate in python3 python3.14 python3.13 python3.12 python3.11 python3.10; do
      if command -v "$candidate" >/dev/null && "$candidate" -c 'import numpy' >/dev/null 2>&1; then
        PYTHON=$candidate
        break
      fi
    done
  fi
  if [ -z "${PYTHON:-}" ]; then
    echo 'The optional tests need NumPy. Set PYTHON to a Python executable with NumPy installed.' >&2
    exit 1
  fi
  "$PYTHON" -c 'import sys,numpy; print("Python", sys.version.split()[0], "NumPy", numpy.__version__)'
  "$PYTHON" -m unittest -v test_estimator test_weighted
  "$PYTHON" estimator.py
  "$PYTHON" weighted_demo.py
  "$PYTHON" stress.py
fi
