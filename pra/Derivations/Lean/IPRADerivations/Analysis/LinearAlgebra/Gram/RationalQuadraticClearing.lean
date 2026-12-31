import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdjointBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticBasisChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight

/-! # One denominator for all blocks after an outer change of basis

The two basis matrices contribute one denominator each. The middle
factor uses the common denominator of the point, so the product is
independent of the local index and of both block indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockSchur (blk blk_scaleMat)
open RationalDivision (rationalEq_refl)
open RationalDoubleCoset (point point_cleared_multiple)
open RationalKroneckerProduct (matKron matKron_scale_left)
open RationalMatrixAlgebra
open RationalMatrixDenominator (clear subst_clear family subst_family family_positive)
open RationalMatrixScaling (scaleMat subst_scaleMat wellFormedRect_scaleMat
  scaleMat_mul_right scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixValuation (nat_scale_mul)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B d e m k r s i j u v h U : PTm n}

namespace RationalIntegralBlocks

theorem integer_scaled_mul (a : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A m k) m k)
    (b : Γ ⊢[PRAAx] integerRect (scaleMat (natCode e) B k r) k r) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode (d*e)) (matMul A B m k r) m r) m r := by
  refine integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (matEq_symm ?_) (integer_mul a b)
  exact ipra_chain matEq_trans [
    scaleMat_mul_right (natCode d) A (scaleMat (natCode e) B k r) m k r,
    scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left (natCode e) A B m k r),
    nat_scale_mul d e _ m r]

theorem integer_scaled_kron (a : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A m k) m k)
    (b : Γ ⊢[PRAAx] integerRect B r s) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) (matKron A B m k r s) (m*r) (k*s)) (m*r) (k*s) :=
  integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (matKron_scale_left _ _ _ _ _ _ _)) (integer_kron a b)

theorem integer_scaled_blk
    (a : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A (u*h) (v*h)) (u*h) (v*h))
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) (blk A i j h) h h) h h :=
  integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (blk_scaleMat _ _ _ _ _ _ _ hi hj)) (integer_blk a hi hj)

#print axioms integer_scaled_mul
#print axioms integer_scaled_kron
#print axioms integer_scaled_blk

end RationalIntegralBlocks

namespace RationalQuadratic

open RationalIntegralBlocks (integerRect subst_integerRect integer_identity
  integer_scaled_mul integer_scaled_kron integer_scaled_blk)

theorem outer_integer (L R : PTm n) (size : Γ ⊢[PRAAx] h ≐ m*two)
    (a : Γ ⊢[PRAAx] integerRect (scaleMat (natCode d) A h h) h h) :
    let c := clear L m m * (d * clear R m m)
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode c) (outerChange L A R m) (m*two) (m*two))
      (m*two) (m*two) := by
  ipra_rw [size] at a using [subst_integerRect,subst_scaleMat]
  exact integer_scaled_mul
    (integer_scaled_kron (RationalMatrixDenominator.integer L m m) (integer_identity two))
    (integer_scaled_mul a
      (integer_scaled_kron (RationalMatrixDenominator.integer R m m) (integer_identity two)))

def outerScale (F : PTm 2) (L R U m D t : PTm n) :=
  clear L m m * (family F (U*(two*m)) D t * clear R m m)

ipra_subst outerScale [subst_clear,subst_family]

theorem outer_scale_positive (F : PTm 2) (L R U m D t : PTm n) :
    Γ ⊢[PRAAx] le one (outerScale F L R U m D t) :=
  Common.one_le_mul _ _ (RationalMatrixDenominator.positive L m m)
    (Common.one_le_mul _ _ (family_positive F (U*(two*m)) D t)
      (RationalMatrixDenominator.positive R m m))

theorem outer_cleared (F : PTm 2) (L R m D t p : PTm n)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    let A := point F p D (U*(two*m)) t
    let c := outerScale F L R U m D t
    Γ ⊢[PRAAx] integerRect
      (scaleMat (natCode c) (outerChange L (blk A i j (two*m)) R m) (m*two) (m*two))
      (m*two) (m*two) :=
  outer_integer L R (mul_comm two m) (integer_scaled_blk
    (point_cleared_multiple F (U*(two*m)) D t p (dvd_refl _)) hi hj)

#print axioms outer_integer
#print axioms subst_outerScale
#print axioms outer_scale_positive
#print axioms outer_cleared

end RationalQuadratic
end LeanProofs.IPRA.Analysis
