# Euclidean Rellich–Kondrachov theorem

This directory contains 15 Lean modules from Adam Benenson’s
[rellich-kondrachov at commit `70f85d4c`](https://github.com/abenenson/rellich-kondrachov/tree/70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23),
distributed under the [Apache License 2.0](LICENSE).

The QRH proof uses `isCompactOperator_h1OnToL2` in
[`RadialWindows`](../OAI/NumberTheory/DirichletL/CubicSieve/RadialWindows.lean)
to prove compactness for families of functions supported in a fixed compact set.
The imported sources comprise [`Euclidean.Rellich`](Analysis/FunctionalSpaces/Sobolev/Euclidean/Rellich.lean)
and its transitive dependencies outside Mathlib.

Upstream targets Lean and Mathlib 4.29.1. This copy retains the module names
and adapts the sources for 4.36.0.
