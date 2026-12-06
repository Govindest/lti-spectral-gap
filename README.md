# Failure of exact periodic-gap convergence for a local SDP hierarchy

For every integer q ≥ 3, a translation-invariant, nearest-neighbor, frustration-free quantum spin chain on q local states has periodic gap 1 on every ring of length at least q. The Rai–Kull–Emonts–Tura–Schuch–Baccari local SDP has exact value 1/q at every admissible level. This disproves unrestricted exact convergence to the periodic gap. The construction has q ground states. The separate gap-detection and noncommuting unique-ground-state questions are outside this result.

- [Manuscript](manuscript.pdf)
- [Source-statement and priority audit](SOURCE_AND_PRIORITY.md)
- [Combined Hermitian theorem](lean/HermitianSDP.lean)
- [Section 5 limit statement](lean/SourceConvergence.lean)
- [Commuting unique-state theorem](COMMUTING_UNIQUE.md)

Lean 4.36 checks the diagonal model and the bridge to the full complex Hermitian SDP. The limit statement uses the infimum of the positive periodic spectrum and the supremum of the feasible Hermitian bounds. A separate independently audited written theorem proves finite exact convergence in the commuting unique-ground-state regime. The independent AI reviewer reconstructed the Ising obstruction. The priority assessment for the all-level clock family is provisional. No independent human peer review is documented.

## Replay

Run from the release root with Python 3, Bash, Elan, and Lake installed.

```bash
set -euo pipefail
python3 replay.py | diff - certificates/REPLAY.txt
(cd lean && lake exe cache get)
bash replay-lean.sh
shasum -a 256 -c SHA256SUMS
```

The Python output includes ancillary controls for a diagonal unique-vacuum example. The release theorem concerns the clock family. Lean and Mathlib are pinned by the files in lean/. Third-party dependencies retain their own licenses and are not redistributed here. This package grants no additional reuse license.

## Contributions

MathLab research note. Govind Ramanan is the release contact and directs the research and verification workflows. AI agents contributed substantively to discovery, mathematical proof, independent reconstruction, exact computation and formal verification.
