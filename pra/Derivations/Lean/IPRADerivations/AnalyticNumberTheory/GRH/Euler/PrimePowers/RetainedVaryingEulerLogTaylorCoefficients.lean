import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogNameFold
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential

/-! Convert the named logarithmic-moment recurrence to the coefficient
convolution for Taylor expansion in the negative displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogTaylorCoefficients

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.Combinatorics.Stirling (gle_of_le)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)
open ComplexLogarithmRemainder (oneCode scale normSq normSq_one mul)
open GaussianRootAlgebra (equal equal_of_values re_one im_one)
open GaussianRationalHorner (qmul qmul_canonical qmul_represents positive_product represents
  represents_congr canonical_unique)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr rescale_to)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product natScale_represents natScale_canonical)
open GaussianRationalMetric (bounded distanceBounded bounded_of_cleared)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive inverse_factorial_represents)
open RetainedVaryingEulerLogNameFold (productBody productData productTerm product_at named_leibniz_at_precision)
open RetainedVaryingEulerLogRecurrence (factorError)
open RetainedVaryingEulerLogStability (lowerError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The binomial coefficient and the reciprocal output factorial give the
product of the two reciprocal input factorials. -/
theorem inverse_factorial_binomial (k j : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] qmul (inverseFactorial k) (naturalPoint (gb k j)) ≐
      qmul (inverseFactorial (monus k j)) (inverseFactorial j) := by
  let r := monus k j
  let G := gb k j
  let C := qmul (inverseFactorial r) (inverseFactorial j)
  let L := natScale G (inverseFactorial k)
  have bin : Γ ⊢[PRAAx] G ≐ binom k j :=
    (congrMul (gle_of_le hj) (.eqRefl _)).eqTrans (one_mul _)
  have den : Γ ⊢[PRAAx] (fact r*fact j)*G ≐ fact k :=
    (congrMul (mul_comm (fact r) (fact j)) bin).eqTrans (binom_eq hj).eqSymm
  have hK := factorial_positive (Γ := Γ) k
  have hJ := factorial_positive (Γ := Γ) j
  have hR := factorial_positive (Γ := Γ) r
  have left : Γ ⊢[PRAAx] represents L (scale G oneCode) (fact k) :=
    natScale_represents G (inverseFactorial k) oneCode (fact k) hK (inverse_factorial_represents k)
  have oneProduct : Γ ⊢[PRAAx] equal (mul (oneCode : PTm n) oneCode) oneCode := by
    apply equal_of_values <;>
      simp only [GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,re_one,im_one] <;> ring
  have raw : Γ ⊢[PRAAx] represents C (mul oneCode oneCode) (fact r*fact j) :=
    qmul_represents _ _ _ _ _ _ hR hJ (inverse_factorial_represents r) (inverse_factorial_represents j)
  have right := rescale_to C oneCode (fact r*fact j) G (fact k)
    (represents_congr (.eqRefl _) oneProduct (.eqRefl _) raw) den
  exact (qmul_commutative _ _).eqTrans ((natScale_as_product G _).eqSymm.eqTrans
    (canonical_unique L C (scale G oneCode) (fact k) (natScale_canonical _ _) (qmul_canonical _ _) hK left right))

private theorem inverse_factorial_unit (k : PTm n) : Γ ⊢[PRAAx] bounded (inverseFactorial k) one one := by
  have h := factorial_positive (Γ := Γ) k
  have left : Γ ⊢[PRAAx] (one*one)*normSq (oneCode : PTm n) ≐ one :=
    (congrMul (one_mul one) normSq_one).eqTrans (one_mul one)
  have right : Γ ⊢[PRAAx] (one*one)*(fact k*fact k) ≐ fact k*fact k := by ipra_ring
  exact bounded_of_cleared _ _ _ _ _ h (le_refl one) (inverse_factorial_represents k)
    (le_congr left.eqSymm right.eqSymm (positive_product _ _ h h))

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
  exact (multiply_body_at productBody (inverseFactorial k) j Z).eqTrans
    ((qmul_congr (.eqRefl _) (product_at s q o a b u v den floor k j)).eqTrans
      ((qmul_associative (inverseFactorial k) (naturalPoint (gb k j)) (qmul U H)).eqSymm.eqTrans
        ((qmul_congr (inverse_factorial_binomial k j hj) (.eqRefl _)).eqTrans
          (qmul_shuffle (inverseFactorial r) (inverseFactorial j) U H))))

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
