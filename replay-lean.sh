#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp "$here"/lean/*.lean "$scratch/"
(
  cd "$here/lean"
  lake env bash -c 'set -e; cd "$1"; export LEAN_PATH=".:$LEAN_PATH"
    lean -o PeriodicEnergy.olean PeriodicEnergy.lean
    lean -o PeriodicAttainment.olean PeriodicAttainment.lean
    lean -o WindowHierarchy.olean WindowHierarchy.lean
    lean CertificateAlgebra.lean
    lean -o ClockCounterexample.olean ClockCounterexample.lean
    lean -o HermitianSDP.olean HermitianSDP.lean
    lean SourceConvergence.lean' replay "$scratch"
)
