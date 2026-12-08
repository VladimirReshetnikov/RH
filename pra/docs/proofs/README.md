# Delivered iPRA proof packets

The [iPRA unification plan](../../UNIFICATION-PLAN.md)
gives the target interface for future verified
derivations of these delivered proofs.

This directory holds the research packets that were delivered as archives from 14 to
22 November 2026: 33 to `docs/drafts`, and 150 to
`Logic/PrimitiveRecursiveArithmetic/docs/incoming`. Each packet gives a human-readable proof of a classical theorem
of analysis, number theory or geometry. Each proof is in a finitary, quantitative form meant
for intuitionistic primitive recursive arithmetic (iPRA). Most packets also include
exact-arithmetic reference code and a Lean formalization plan or scaffold aimed at the iPRA
development in [`ConciseIPRA`](../../ConciseIPRA/README.md).

The packets are filed as delivered. Nothing in them was rerun, checked, compiled or edited
for this placement. The Lean files have not been built, and the summaries in the table below
only repeat what each packet says about itself. Several packets say that their Lean files are
uncompiled specifications or outlines, or that part of what was asked for is not proved.

## Layout

- The packets are grouped by mathematical area, one subdirectory per area (see
  [Packets](#packets)). Within its area, each archive has one directory, named after the
  archive without `.zip`; a second archive delivered under a file name already used gets the
  suffix `_2`. The grouping is by the main theorem of each packet; several
  packets touch more than one area.
- Almost every archive wraps its files in a single top directory. That directory is removed,
  so the archive member `<wrapper>/<path>` is the file `<area>/<directory>/<path>` here. The
  tables below give each wrapper, or `none` for an archive without one.
- Text files are stored under the repository's `.gitattributes`, which normalizes line
  endings to LF. Other bytes are as delivered.


## Omitted members

The 183 archives hold 6,572 members: 5,844 placed here and 728 omitted (224 `.gitignore`-matched logs/checksums, 58 checksum manifests, 78 sibling-packet copies, 1 sibling archive, 363 repository copies, and 4 intra-packet duplicates). Every omitted member is listed in [`OMITTED.tsv`](OMITTED.tsv); full category notes and git recovery instructions are in [`OMITTED-NOTES.md`](OMITTED-NOTES.md).

## Areas

| Area | Packets | Focus | Catalog |
|---|---:|---|---|
| [`algebra/`](algebra/README.md) | 9 | Roots of polynomials, their expansions, and field-theoretic impossibility. | [`algebra/README.md`](algebra/README.md) |
| [`analysis/`](analysis/README.md) | 19 | Calculus, special functions, series, contour integration, and the Stokes and implicit function theorems. | [`analysis/README.md`](analysis/README.md) |
| [`analytic-number-theory/`](analytic-number-theory/README.md) | 19 | Primes, prime counting, prime sums, the Möbius and Mertens functions, and the Riemann zeta function. | [`analytic-number-theory/README.md`](analytic-number-theory/README.md) |
| [`combinatorics/`](combinatorics/README.md) | 6 | Combinatorial sequences, their identities, congruences and asymptotics, finite Ramsey theory, finite graph theory, and a survey of finite combinatorics. | [`combinatorics/README.md`](combinatorics/README.md) |
| [`diophantine-number-theory/`](diophantine-number-theory/README.md) | 16 | Diophantine equations, sums of squares, quadratic congruences, Diophantine approximation, geometry of numbers and transcendence, and a survey from elementary to analytic number theory. | [`diophantine-number-theory/README.md`](diophantine-number-theory/README.md) |
| [`foundations/`](foundations/README.md) | 66 | Cross-domain iPRA proof frameworks, finite contracts, demand compilers, observation algebras, and structural calculi. | [`foundations/PACKETS.md`](foundations/PACKETS.md) |
| [`geometry/`](geometry/README.md) | 35 | Euclidean, projective, spherical, and convex geometry, Platonic solids, isoperimetric and surface-extrema problems, and tilings. | [`geometry/PACKETS.md`](geometry/PACKETS.md) |
| [`probability/`](probability/README.md) | 5 | Central limit theorems, expected value, medians, the normal distribution, and constructive probability. | [`probability/README.md`](probability/README.md) |
| [`topology/`](topology/README.md) | 8 | Jordan curve theorem, invariance of dimension, Brouwer/hairy-ball theorems, knot theory, and general constructive topology. | [`topology/README.md`](topology/README.md) |
| **Total** | **183** | | |
