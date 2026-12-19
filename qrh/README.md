# The quasi-Riemann hypothesis

OpenAI’s proof shows that the Riemann zeta function has no zeros in the half-plane $\Re(s) > 7/8$.
The theorem [`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`](OAI/NumberTheory/DirichletL/Nonvanishing.lean)
uses Mathlib’s `riemannZeta` directly.

```lean
theorem riemannZeta_ne_zero_of_seven_eighths_lt_re
    {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) : riemannZeta s ≠ 0
```

## Build

This directory is a standalone Lake project. From the RH repository root, run

```sh
cd qrh
leap cache get
leap build
```

The default target [`QRH.lean`](QRH.lean) checks the theorem against the
[upstream statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/QuasiRiemannHypothesis.lean)
and prints its axioms. The [upstream check](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/QuasiRiemannHypothesis.json)
allows `propext`, `Classical.choice` and `Quot.sound`.

For stock Lean, use `lake exe cache get` followed by `lake build` in this directory.
If an Elan override selects Leap, use `lake +leanprover/lean4:v4.36.0` in place of `lake`.

## Sources and scope

The [OpenAI formalization](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/003.md)
is pinned here to [`openai/math` at `d8a83e95`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/DirichletL).
The import starts from the 2,924 modules needed by
`OAI.NumberTheory.DirichletL.Nonvanishing`. The zeta and Dirichlet statements
share that file. The proof uses Hecke theory internally. The separate Hecke
nonvanishing endpoint and the Landau–Siegel zero project are omitted.
This project is independent of the [full GRH proof](../grh/Lean/grh/README.md)
and the [iPRA development](../pra/README.md).

RH Contributors adapted the sources from Lean 4.34.1 to [Lean 4.36.0](lean-toolchain)
and the [matching Mathlib release](lake-manifest.json).
The [prime-counting adapter](OAI/NumberTheory/DirichletL/PrimeCounting/Wiener.lean)
uses Mathlib’s Chebyshev bounds and Wiener–Ikehara theorem in place of the
upstream dependency on `PrimeNumberTheoremAnd`. The proof also uses
[15 modules of Adam Benenson’s Rellich–Kondrachov formalization](RellichKondrachov/README.md).

The OpenAI sources are distributed under the [Apache License 2.0](LICENSE).
The Rellich–Kondrachov sources carry their [own copy of that license](RellichKondrachov/LICENSE).
