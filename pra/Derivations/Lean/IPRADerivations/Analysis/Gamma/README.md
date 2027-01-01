# `Analysis/Gamma`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **785 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Euler Gamma function: Euler/Gauss/Weierstrass/canonical products, poles, negative-axis values/derivatives/critical points, half-integer values, ratio inequalities (Gautschi/Wendel), functional equations (including Gauss multiplication), Bohr–Mollerup uniqueness, digamma, Taylor coefficients, and zeta Dirichlet/Mellin integrals.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `BohrMollerup/` | 29 | Constructive Bohr–Mollerup uniqueness characterization of Gamma. |
| `Convexity/` | 8 | Log-convexity estimates for Gamma. |
| `CriticalPoints/` | 35 | Positive minimum and critical points between negative poles. |
| `Digamma/` | 136 | Digamma comparisons, Bernoulli expansion, log-Gamma derivative, critical points, and two-shift estimates. |
| `Distributions/` | 5 | Gamma distribution identities and bounds. |
| `EulerProducts/` | 189 | Approximants, canonical products, exponents, factorials, finite heads, Gauss products, log-Gamma, and Weierstrass approximants. |
| `FunctionalEquations/` | 89 | Recurrence, reflection, and Gauss multiplication functional equations. |
| `HalfInteger/` | 14 | Half-integer Gamma values, Euler products, positive square roots, and π. |
| `Integrals/` | 14 | Euler integral representation for Gamma via compact quadrature and substitutions. |
| `Names/` | 54 | Pole-free regular names, conjugation, and symmetry. |
| `NegativeAxis/` | 85 | Values, apartness, signs, logarithms, derivatives, and critical points between negative poles. |
| `Poles/` | 17 | Pole search, limits, and local factors. |
| `Ratios/` | 11 | Chords, Gautschi comparisons, and Wendel bounds. |
| `Taylor/` | 25 | Finite polynomials, exponent coefficients, degree tails, coefficient estimates, and named coefficients. |
| `Zeta/` | 74 | Dirichlet series tails/continuity and damped Mellin integrals with endpoint bounds. |

The theorem [`apart`](HalfInteger/SquareRoots/GaussianGammaHalfSqrtApart.lean) transfers a lower bound from Γ(1/2) to the dyadic square root of π. The square agrees with the π quadrature.

The theorem [`square`](FunctionalEquations/Multiplication/Normalization/GaussianNamedQuarterPower.lean) identifies the square of the nonnegative reciprocal fourth root with the reciprocal half-power.

The theorem [`quarter`](FunctionalEquations/Multiplication/Normalization/GaussianReciprocalRootBounds.lean) derives an explicit lower bound and square identity for the reciprocal fourth root of a positive integer.

The theorem [`certified`](FunctionalEquations/Multiplication/Normalization/GaussianNamedRationalRoot.lean) gives a regular nonnegative name for √N / D with a lower bound and a square equal to N / D² for positive N and D.

The theorem [`certified_closed`](HalfInteger/SquareRoots/GaussianNamedPiScale.lean) constructs a name for √(Nπ / √d) / D and proves both the square identity and a lower bound for all positive inputs.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GAMMA-CLAIMS.md`](../../../../GAMMA-CLAIMS.md) — source-ledger audit of all 62 Gamma claim families.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
