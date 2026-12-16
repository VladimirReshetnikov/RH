import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarBasisDuality
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorGeneral

/-! # Duality for all scalar vectors and reversal under an involution -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
variable {C A B T : PTm n}

def dualActions (L K C u h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    adjointAt (Syn.shift L) (Syn.shift K) (Syn.shift C) (Syn.shift u) (Syn.shift h)
      (stdCol (Syn.shift h) (var 0)))

ipra_subst dualActions [Syn.shift_subst,Syn.subst_shift,subst_adjointAt,subst_stdCol]

theorem dualActions_basis (d : Γ ⊢[PRAAx] dualActions L K C u h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] adjointAt L K C u h (stdCol h j) := by
  ipra_elim d at j with [hj] using [dualActions,subst_adjointAt,subst_stdCol]

private theorem advance (d : Γ ⊢[PRAAx] dualActions L K C u h) (hj : Γ ⊢[PRAAx] lt j h)
    (ih : Γ ⊢[PRAAx] adjointAt L K C u h (initial z h j)) :
    Γ ⊢[PRAAx] adjointAt L K C u h (initial z h (succ j)) :=
  adjointAt_congr (matEq_symm (initial_succ z hj))
    (adjointAt_add ih (adjointAt_scale _ (dualActions_basis d hj)))

theorem dualActions_at (z : PTm n) (d : Γ ⊢[PRAAx] dualActions L K C u h) :
    Γ ⊢[PRAAx] adjointAt L K C u h z := by
  suffices all : ∀ k : PTm n, (Γ ⊢[PRAAx] le k h) →
      (Γ ⊢[PRAAx] adjointAt L K C u h (initial z h k)) from
    adjointAt_congr (initial_full z h) (all h (le_refl h))
  intro k hk
  ipra_binduct_upto k using [subst_adjointAt,subst_initial]
  · exact adjointAt_congr (matEq_symm (initial_zero z h)) (adjointAt_zero L K C u h)
  · ipra_step [ih,hlt] with [hk,d] using [subst_dualActions]
    exact advance d (le_trans hlt hk) ih

theorem dualActions_reverse
    (inv : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h)
    (d : Γ ⊢[PRAAx] dualActions L K C u h) :
    Γ ⊢[PRAAx] dualActions K L C u h := by
  unfold dualActions
  ipra_enter [hj] with [inv,d] using [subst_matEq,subst_matMul,subst_identityMat,
    subst_dualActions,subst_adjointAt,subst_stdCol]
  let z := stdCol (Syn.shift h) (var 0)
  let T := Syn.shift C
  let r := Syn.shift h
  have undo := matEq_trans (matEq_symm (matMul_assoc T T z r r r one))
    (matEq_trans (matMul_congr_left z r r one inv) (matMul_id_left z r one))
  refine matEq_symm (matEq_trans
    (transpose_congr_matEq (dualActions_at (matMul T z r r one) d)) ?_)
  exact matEq_trans (transpose_transpose _ _ _) (scalarAt_congr _ _ undo)

#print axioms dualActions_at
#print axioms dualActions_reverse

end LeanProofs.IPRA.Analysis.RationalSplitColumn
