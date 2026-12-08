# `Geometry`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **155 Lean modules** (140 at the top level plus 4 subdirectories) deriving geometric identities, polyhedral classifications, and extremal bounds in `Prf PRAAx` from the packets in [`pra/docs/proofs/geometry/`](../../../../docs/proofs/geometry/README.md).

## Main themes

- **Projective, Euclidean, and spherical geometry:** Desargues's and Pascal's theorems (`DesarguesInternal`, `PascalInternal`), Heron's and Brahmagupta's formulas, Euler–Rodrigues rotation formulas, spherical trigonometry, and conic/affine polynomial certificates.
- **Polyhedra, extrema, and tilings:** the five Platonic solids, isoperimetric and cuboid/oloid surface-extrema bounds, Conway criterion, pentagonal tilings, and aperiodic monotile fragments.

## Subdirectories

| Subdirectory | Files | Focus |
|---|---:|---|
| `Distinct/` | 4 | Analytic conic affine transformations, rational inverses, and polynomial certificates. |
| `Hyperbox/` | 3 | Closed hyperbox families, finite minima, and square-root bounds. |
| `Oloid/` | 4 | Oloid chart, distance identities, mesh, and reduction. |
| `PlatonicSurface/` | 4 | Intrinsic surface geometry for tetrahedron, icosahedron, and dodecahedron. |

## Catalog

- [`MODULES.md`](MODULES.md) — full 155-module catalog linking each file to its source packet and theorems.
