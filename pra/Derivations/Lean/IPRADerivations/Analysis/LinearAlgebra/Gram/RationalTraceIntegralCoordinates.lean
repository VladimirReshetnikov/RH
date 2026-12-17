import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceClearedPlane
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeChart

/-! # Integral projections used in the determinant of a plane chart

The constraint rows and N times the negative rows take integral
values on all integral columns. The number of columns is arbitrary.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockPartitions (upper lower)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_zero_right)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_hcat
  integer_identity integer_zero integer_rect_of_matEq)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq
  scaleMat_mul_right wellFormedRect_scaleMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalSelectedTests (scale_hcat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N g t u h d p k A Y w : PTm n}

theorem extend_lower (a : PTm n)
    (bot : Γ ⊢[PRAAx] integerRect (scaleMat (natCode N) (matMul (lower p h) A h (p+h) (p+h))
      h (p+h)) h (p+h)) :
    let b := p+h
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode N)
      (matMul (lower p h) (extend A b a) h b (b+a)) h (b+a)) h (b+a) := by
  intro b
  have eq := matEq_trans (matMul_hcat_right (Γ := Γ) (lower p h) A (zeroMat b a) h b b a)
    (matEq_hcatMat (matEq_refl _ _ _) (matMul_zero_right h b a (lower p h)))
  have split := matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode N)) eq)
    (scale_hcat _ _ _ _ _ _)
  exact integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) split
    (integer_hcat bot (integer_scale N (integer_zero h a)))

theorem coordinates_integral (P : PTm n) (pos : Γ ⊢[PRAAx] le one g)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t)) (hn : Γ ⊢[PRAAx] le one N) :
    let x := coordinates P N g t h
    Γ ⊢[PRAAx] integerRect x.constraint (t*h) (u*h) ⋏
      integerRect (scaleMat (natCode N) x.negPart h (u*h)) h (u*h) := by
  intro x
  let s := monus g one
  let k := s*h
  let r := t*h
  have rank : Γ ⊢[PRAAx] g ≐ s+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  have eq : Γ ⊢[PRAAx] g*h ≐ s*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have base : Γ ⊢[PRAAx] integerRect
      (scaleMat (natCode N) (matMul (lower (g*h) h) (middleChange P N k h)
        h (g*h+h) (g*h+h)) h (g*h+h)) h (g*h+h) := by
    ipra_rw [eq,add_assoc k h h] using [subst_integerRect,subst_scaleMat,subst_matMul,
      RationalBlockPartitions.subst_lower]
    exact middle_lower P k h hn
  ipra_rw [dim] using [subst_integerRect,subst_scaleMat]
  exact .andI (integer_mul (integer_hcat (integer_identity r) (integer_zero r r))
    (integer_hcat (integer_zero (r+r) (g*h+h)) (integer_identity (r+r)))) (extend_lower (r+r) base)

theorem integral_products (P : PTm n) (pos : Γ ⊢[PRAAx] le one g)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t)) (hn : Γ ⊢[PRAAx] le one N)
    (cols : Γ ⊢[PRAAx] integerRect Y (u*h) w) :
    let x := coordinates P N g t h
    Γ ⊢[PRAAx] integerRect (matMul x.constraint Y (t*h) (u*h) w) (t*h) w ⋏
      integerRect (scaleMat (natCode N) (matMul x.negPart Y h (u*h) w) h w) h w := by
  intro x
  have rows := coordinates_integral (h := h) P pos size hn
  exact .andI (integer_mul rows.andE₁ cols)
    (integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
      (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) (integer_mul rows.andE₂ cols))

#print axioms coordinates_integral
#print axioms integral_products

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
