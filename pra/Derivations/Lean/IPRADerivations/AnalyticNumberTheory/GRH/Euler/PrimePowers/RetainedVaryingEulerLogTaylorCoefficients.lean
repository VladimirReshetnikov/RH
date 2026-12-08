import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogNameFold
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Convert the named logarithmic-moment recurrence to the coefficient
convolution for Taylor expansion in the negative displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogTaylorCoefficients

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.Combinatorics.Stirling (gle_of_le)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive inverse_factorial_represents)
open RetainedVaryingEulerLogNameFold (productBody productData product_at named_leibniz_at_precision)
open RetainedVaryingEulerLogRecurrence (factorError)
open RetainedVaryingEulerLogStability (lowerError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The binomial coefficient and the reciprocal output factorial give the
product of the two reciprocal input factorials. -/
theorem inverse_factorial_binomial (k j : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] qmul (inverseFactorial k) (naturalPoint (gb k j)) ≐
      qmul (inverseFactorial (monus k j)) (inverseFactorial j) := by
  have bin : Γ ⊢[PRAAx] gb k j ≐ binom k j := (congrMul (gle_of_le hj) (.eqRefl _)).eqTrans (one_mul _)
  ipra_gauss_eq with [factorial_positive k, factorial_positive j, factorial_positive (monus k j),
    inverse_factorial_represents k, inverse_factorial_represents (monus k j),
    inverse_factorial_represents j, bin, binom_eq hj]

private theorem inverse_factorial_unit (k : PTm n) : Γ ⊢[PRAAx] bounded (inverseFactorial k) one one := by
  ipra_gauss_bound with [factorial_positive k, inverse_factorial_represents k]

/-- Every actual summand in the normalized fold is the product of the
two named Taylor coefficients at their original complementary orders. -/
theorem coefficient_product_at (s q o a b u v den floor k j : PTm n)
    (hj : Γ ⊢[PRAAx] le j k) :
    let Z := productData s q o a b u v den floor k
    let r := monus k j
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den r)
    let H := ap2 RetainedVaryingEulerLogName.nameF s (RetainedVaryingEulerLogName.data q o a b u v den floor j)
    Γ ⊢[PRAAx] inst2 (multiplyBody productBody) j (pairT (inverseFactorial k) Z) ≐
      qmul (qmul (inverseFactorial r) U) (qmul (inverseFactorial j) H) := by
  intro Z r U H
  ipra_gauss_eq with [multiply_body_at productBody (inverseFactorial k) j Z,
    product_at s q o a b u v den floor k j, inverse_factorial_binomial k j hj]

/-- The normalized fold gives the next Dirichlet moment divided by the
output factorial. Its error is still controlled by the original named
Leibniz estimate. -/
theorem coefficient_recurrence (s q o a b u v den floor k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den) :
    let Z := productData s q o a b u v den floor k
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded (sum (multiplyBody productBody) (succ k) (pairT (inverseFactorial k) Z))
      (qmul (inverseFactorial k) U)
      (one*(succ k*lowerError b k one+(succ k*factorError b k+two))) (unit s) := by
  intro Z U
  have scaled := distance_mul_left_one (unit_positive s) (inverse_factorial_unit k)
    (named_leibniz_at_precision s q o a b u v den floor k hs)
  exact distance_congr (sum_multiply productBody (inverseFactorial k) (succ k) Z).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogTaylorCoefficients
