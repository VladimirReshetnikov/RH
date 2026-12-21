import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentations

/-! # Absolute values of products of rational numbers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbsoluteProduct

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_mul zabs_sq)
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_represents)
open RationalPrimeValuation (nonzero)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalMetric (comparison_of_cleared)
open RationalArgmin (rationalLE rationalLE_congr rationalEq denominator_positive)
open RationalArithmetic (multiply multiply_guard multiply_value represents)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr)
open RationalRepresentations (represents_self represents_multiply)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_fraction {x y A D : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] represents x (ZT.ofNat A) D)
    (hy : Γ ⊢[PRAAx] represents y (ZT.ofNat A) D) : Γ ⊢[PRAAx] rationalEq x y := by
  have le : Γ ⊢[PRAAx] le (D*A) (A*D) := le_congr (.eqRefl _) (mul_comm D A) (le_refl _)
  exact RationalArgmin.antisymm (comparison_of_cleared x y A A D D hD hD hx hy le)
    (comparison_of_cleared y x A A D D hD hD hy hx le)

theorem abs_congr {x y : PTm n} (h : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs x) (scalarAbs y) :=
  same_fraction (denominator_positive x)
    (scalar_abs_represents x _ _ (represents_self x))
    (scalar_abs_represents y _ _ (RationalGaussianEmbedding.rational_cross x y h))

theorem abs_mul (x y : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (multiply x y)) (multiply (scalarAbs x) (scalarAbs y)) := by
  have prod := represents_multiply x y _ _ _ _ (represents_self (Γ := Γ) x) (represents_self y)
  refine same_fraction (RationalAlgebra.positive_product (denominator_positive x)
    (denominator_positive y)) (scalar_abs_represents _ _ _ prod) ?_
  refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (represents_multiply _ _ _ _ _ _ (scalar_abs_represents x _ _ (represents_self x))
      (scalar_abs_represents y _ _ (represents_self y)))
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.sound (zabs_mul (Γ := Γ) (numeratorOf x) (numeratorOf y)),
    Q.mk_mul, map_mul]

theorem abs_split {h a c y : PTm n}
    (eq : Γ ⊢[PRAAx] rationalEq h (multiply (multiply a c) y)) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs h)
      (multiply (multiply (scalarAbs a) (scalarAbs c)) (scalarAbs y)) :=
  rationalEq_trans (abs_congr eq) (rationalEq_trans (abs_mul _ _)
    (rationalEq_multiply_congr (abs_mul a c) (RationalDivision.rationalEq_refl _)))

export GaussianRationalL1 (le_abs)

/-- A rational with denominator one squares to the natural square of its
absolute numerator, even if the original code is not normalized. -/
theorem integer_square_exact {x : PTm n} (den : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] multiply x x ≐ natCode (zabs (numeratorOf x) * zabs (numeratorOf x)) := by
  have hd : Γ ⊢[PRAAx] RationalArithmetic.productDenominator x x ≐ one :=
    (congrMul den den).eqTrans (one_mul one)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (multiply_value x x) (natCode_represents _) (RationalArithmetic.product_denominator_positive x x)
    (le_refl one)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, zabs_sq, natEq hd]

theorem integer_square_at (x : PTm n) {z : PTm n} (den : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (low : Γ ⊢[PRAAx] le z (zabs (numeratorOf x)*zabs (numeratorOf x))) :
    Γ ⊢[PRAAx] rationalLE (natCode z) (multiply x x) :=
  rationalLE_congr (.eqRefl _) (integer_square_exact den).eqSymm (natCode_order _ _ low)

theorem integer_square (x : PTm n) (den : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (nz : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] rationalLE (natCode one) (multiply x x) :=
  integer_square_at x den (Common.one_le_mul _ _ nz nz)

#print axioms integer_square_exact
#print axioms integer_square_at
#print axioms abs_split
#print axioms le_abs

end LeanProofs.IPRA.Analysis.RationalAbsoluteProduct
