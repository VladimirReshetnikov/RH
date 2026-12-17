import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicActions

/-! # Composition of signed shifts and the regular representation -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open RationalBlockTriangular (matNeg subst_matNeg matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat stdCol subst_stdCol matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j h t r u : PTm n}

open RationalStarAlgebraTraceForm (regRep regRep_stdCol regRep_neg regRep_congr_matEq)

theorem shift_zero (h : PTm n) :
    Γ ⊢[PRAAx] matEq (shiftMatrix h zero) (identityMat h) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] using [subst_matEq,subst_matMul,subst_stdCol,subst_shiftMatrix,subst_identityMat]
  refine matEq_trans (shift_basis zero hj) (matEq_trans (matEq_of_eq ?_) (matEq_symm
    (matMul_id_left _ _ one)))
  ipra_scope s sh Δ
  have sum : Δ ⊢[PRAAx] zero + (var 0 : PTm (n+1)) ≐ var 0 := zero_add _
  ipra_rw [sum] using [subst_power]
  exact below hj

theorem add_bound (hi : Γ ⊢[PRAAx] le i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] lt (i+j) (h+h) :=
  le_congr (add_succ i j) (.eqRefl _) (Common.add_le_add hi hj)

theorem shift_product (t : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h t) (shiftMatrix h i) h h h) (shiftMatrix h (t+i)) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hi] using [subst_matEq,subst_matMul,subst_stdCol,subst_shiftMatrix]
  ipra_scope s sh Δ
  have bound := add_bound (le_of_lt hi) hj
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans
    (matMul_congr_right _ _ _ _ (shift_basis (sh i) hj)) (matEq_trans (shift_power (sh t) bound)
      (matEq_trans (matEq_of_eq ?_) (matEq_symm (shift_basis _ hj)))))
  ipra_rw [add_assoc (sh t) (sh i) (var 0)] using [subst_power]

theorem shift_wrap (t : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (shiftMatrix h (t+h)) (matNeg (shiftMatrix h t) h h) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hh] using [subst_matEq,subst_matMul,subst_stdCol,subst_shiftMatrix,subst_matNeg]
  ipra_scope s sh Δ
  have sum : Δ ⊢[PRAAx] sh t+sh h+var 0 ≐ sh t+var 0+sh h := by ipra_ring
  refine matEq_trans (shift_basis _ hj) (matEq_trans ?_ (matEq_symm
    (matEq_trans (matMul_neg_left _ _ _ _ _) (matNeg_congr_matEq (shift_basis (sh t) hj)))))
  ipra_rw [sum] using [subst_matEq,subst_power]
  exact wrap _ hh

private theorem regular_low (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (regRep (basis h) h (power h i)) (shiftMatrix h i) h h :=
  matEq_trans (regRep_congr_matEq (matEq_of_eq (below hi)))
    (matEq_trans (regRep_stdCol _ _ _ hi) (matEq_of_eq (basis_at hi)))

theorem regular_power (hi : Γ ⊢[PRAAx] lt i (h+h)) :
    Γ ⊢[PRAAx] matEq (regRep (basis h) h (power h i)) (shiftMatrix h i) h h := by
  ipra_rcases lt_or_le i h as low | high with [hi]
  · exact regular_low low
  have split := split_high high hi
  have hh : le h i :: Γ ⊢[PRAAx] le one h := by ipra_le! with [split.andE₂]
  ipra_rw [split.andE₁] using [subst_matEq,RationalStarAlgebraTraceForm.subst_regRep,
    subst_power,subst_shiftMatrix]
  exact matEq_trans (regRep_congr_matEq (wrap _ hh))
    (matEq_trans (regRep_neg _ _ _) (matEq_trans (matNeg_congr_matEq (regular_low split.andE₂))
      (matEq_symm (shift_wrap _ hh))))

#print axioms shift_zero
#print axioms shift_product
#print axioms shift_wrap
#print axioms regular_power

end LeanProofs.IPRA.Analysis.RationalNegacyclic
