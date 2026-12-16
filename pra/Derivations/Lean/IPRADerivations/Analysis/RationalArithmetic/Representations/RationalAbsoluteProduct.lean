import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentations

/-! # Absolute values of products of rational numbers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbsoluteProduct

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_mul)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalMetric (comparison_of_cleared)
open RationalArgmin (rationalEq rationalLE denominator_positive)
open RationalArithmetic (multiply represents)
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

private theorem le_abs_scaled (u : ZT n) (D : PTm n) :
    Γ ⊢[PRAAx] zle (u * ZT.ofNat D) (ZT.ofNat (zabs u) * ZT.ofNat D) := by
  have h : Γ ⊢[PRAAx] le u.pos (u.neg + zabs u) :=
    le_trans (Common.le_add_monus _ _) (add_le_add_left _ (le_add_right _ _))
  change Γ ⊢[PRAAx] le (u.pos*D + u.neg*zero + (zabs u*zero + zero*D))
    (zabs u*D + zero*zero + (u.pos*zero + u.neg*D))
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right D h)

theorem le_abs (x : PTm n) : Γ ⊢[PRAAx] rationalLE x (scalarAbs x) :=
  RationalArithmetic.order_of_representations x _ _ _ _ _ (represents_self x)
    (scalar_abs_represents x _ _ (represents_self x))
    (denominator_positive x) (denominator_positive x) (le_abs_scaled _ _)

#print axioms abs_split
#print axioms le_abs

end LeanProofs.IPRA.Analysis.RationalAbsoluteProduct
