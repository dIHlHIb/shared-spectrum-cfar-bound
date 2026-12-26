#!/bin/sh
# Copyright (c) 2026 dIHlHIb. MIT.
set -eu
cd "$(dirname "$0")"
LC_ALL=C
CC=cc
export LC_ALL CC
# LEAN can name another lean executable, by absolute path or on PATH.
run() { "${LEAN:-lean}" -j1 "$@"; }
fail() { echo "$*" >&2; exit 1; }
modules='Comparison Cutoffs Polynomial Degree Strip Interpolation Lagrange Weights Fractions Coefficient'
tmp=./.check-$$
mkdir "$tmp"
cleanup() {
  rm -f "$tmp"/*.lean "$tmp"/*.olean "$tmp"/out
  rmdir "$tmp"
}
trap cleanup 0
trap 'exit 1' INT HUP TERM
run --version >"$tmp/out"
grep -F 'version 4.19.0,' "$tmp/out" || fail 'Expected Lean 4.19.0'
for src in lean/*.lean; do
  name=${src##*/}
  case " $modules " in
    *" ${name%.lean} "*) ;;
    *) fail "Unlisted module $name" ;;
  esac
  if grep -En '(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|extern|opaque|syntax|macro|elab|notation|infix[lr]?|prefix|postfix|initialize|run_tac|skipKernelTC|csimp|reduceBool|partial)([^[:alnum:]_]|$)' "$src"; then
    fail "Forbidden construct in $src"
  fi
  cp "$src" "$tmp/"
done
# Build in isolation. Only Std and earlier checked modules may be imported.
check() (
  cd "$tmp"
  export LEAN_PATH=.
  seen='Std'
  for m in $modules; do
    awk -v allowed=" $seen " '
      /^[[:space:]]*import/ {
        if (NF!=2 || $1!="import" || !index(allowed," "$2" ")) exit 1
        n++
      }
      END { if (!n) exit 1 }' "$m.lean" || fail "Import in $m"
    run -DwarningAsError=true -o "$m.olean" "$m.lean" >out 2>&1 || { cat out; fail "$m"; }
    cat out
    awk -v expected="$(grep -c '^#print axioms ' "$m.lean")" '
      /^\047[[:alnum:]_.]+\047 does not depend on any axioms$/ { count++; next }
      /^\047[[:alnum:]_.]+\047 depends on axioms: \[[^]]+\]$/ {
        count++
        sub(/^.*\[/,""); sub(/\]$/,"")
        k=split($0,a,", ")
        for (i=1;i<=k;i++)
          if (a[i]!="propext" && a[i]!="Quot.sound" && a[i]!="Classical.choice") exit 1
        next
      }
      { exit 1 }
      END { if (!expected || count!=expected) exit 1 }
    ' out || fail "Unexpected output in $m"
    for name in $(sed -n 's/^#print axioms //p' "$m.lean"); do
      grep -F ".$name'" out >/dev/null || fail "Missing report $name"
    done
    seen="$seen $m"
  done
)
check
audit() {
  file=$1
  shift
  for name do
    grep -Fx "#print axioms $name" "$tmp/$file.lean" >/dev/null || fail "Missing $name"
  done
}
# Require a diagnostic inside this proof, not a missing import or a timeout.
mutate() (
  cd "$tmp"
  export LEAN_PATH=.
  first=$(sed -n "/$2/=" "$1.lean")
  test -n "$first" || fail "Missing target $2"
  sed "${first}s/$2/$3/" "$1.lean" >Mutant.lean
  if cmp -s "$1.lean" Mutant.lean; then fail 'Unchanged statement'; fi
  if run Mutant.lean >out 2>&1; then fail "Accepted $3"; fi
  awk -F: -v a="$first" -v b="$((first+$4))" '
    /Mutant.lean:[0-9]+:[0-9]+: error:/ && $2>=a && $2<=b &&
      /type mismatch|unsolved goals|omega|tactic|failed to prove|invalid constructor|has type/ { found=1 }
    END { exit !found }
  ' out || { cat out; fail "No local proof rejection of $3"; }
  echo "Rejected $3"
)
audit Comparison guard moments dominates cap saturation shifts factors
audit Cutoffs uniqueLead sound lowFail lowSafe highFail highSafe firstGrid secondGrid
audit Polynomial divide shift divisible
audit Degree linear roots unique
audit Fractions fractions averaging
audit Strip laplaceJet denominatorJet numeratorJet
audit Interpolation matchesIff reduction solveMatches interpolate signs
audit Lagrange leadingBlend distinctInterpolation
audit Coefficient coefficient cutoffs gridReduction
audit Weights distinctFormula exampleNodes
mutate Cutoffs 'Endpoint 575333025 10000 false' 'Endpoint 575333024 10000 false' 3
mutate Interpolation 'Sign 864674471 1000000 true' 'Sign 864674472 1000000 true' 4
mutate Weights 'coeff 1 (blend w l) = 16' 'coeff 1 (blend w l) = 17' 3
mutate Cutoffs 'Endpoint 864674472 1000000 false' 'Endpoint 864674471 1000000 false' 3
mutate Cutoffs 'Endpoint 575333024 10000 true' 'Endpoint 575333025 10000 true' 3
mutate Polynomial 'power (linear 1) 3' 'power (linear 1) 2' 16
echo PASS
