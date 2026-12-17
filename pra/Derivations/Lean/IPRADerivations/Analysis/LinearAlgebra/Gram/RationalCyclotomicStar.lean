import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicInversion

/-! # The integral involution on the cyclotomic algebra -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat stdCol subst_stdCol matMul_stdCol
  isStarAlg isStarAlgBasis regRep subst_regRep regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j : PTm n}

theorem conjugate_action (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h s) (stdCol h i) h h one)
      (power h s (inverseIndex (h+s) i)) h one :=
  matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (below hs hm hi))) (conjugate_power i hs hm)

theorem conjugate_col (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (colOfMat (conjugation h s) i h) (power h s (inverseIndex (h+s) i)) h one :=
  matEq_trans (matEq_symm (matMul_stdCol _ _ _ _ hi)) (conjugate_action hs hm hi)

theorem involution (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h s) (conjugation h s) h h h) (identityMat h) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [hs,hm] using [subst_matEq,subst_matMul,subst_stdCol,subst_conjugation,
    subst_identityMat]
  ipra_scope i sh _
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (conjugate_action hs hm hi))
      (matEq_trans (conjugate_power _ hs hm) (matEq_trans (matEq_of_eq (power_twice i _ hs))
        (matEq_trans (below hs hm hi) (matEq_symm (matMul_id_left _ _ one))))))

private theorem conjugate_at (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hj : Γ ⊢[PRAAx] lt j h) :
    let A := shiftMatrix h s t
    let C := conjugation h s
    Γ ⊢[PRAAx] matEq (matMul C (matMul A (matMul C (stdCol h j) h h one) h h one) h h one)
      (matMul (shiftMatrix h s (inverseIndex (h+s) t)) (stdCol h j) h h one) h one := by
  intro A C
  have middle := matEq_trans (matMul_congr_right A h h one (conjugate_action hs hm hj))
    (shift_power t _ hs hm)
  exact matEq_trans (matMul_congr_right C h h one middle)
    (matEq_trans (conjugate_power _ hs hm) (matEq_trans (matEq_of_eq (power_difference t j h hs))
      (matEq_symm (shift_basis _ hs hm hj))))

theorem conjugate_shift (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    let C := conjugation h s
    Γ ⊢[PRAAx] matEq (matMul C (matMul (shiftMatrix h s t) C h h h) h h h)
      (shiftMatrix h s (inverseIndex (h+s) t)) h h := by
  dsimp only
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hs,hm] using [subst_matEq,subst_matMul,subst_stdCol,subst_conjugation,
    subst_shiftMatrix,subst_inverseIndex]
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (matMul_assoc _ _ _ _ _ _ _)) (conjugate_at _ hs hm hj))

theorem star (hh : Γ ⊢[PRAAx] le one h) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] isStarAlg (basis h s) (stdCol h zero) (conjugation h s) h := by
  refine .andI (algebra hh hs hm) (.andI (involution hs hm) ?_)
  unfold isStarAlgBasis
  ipra_enter [hi] with [hs,hm] using [subst_matEq,subst_matMul,subst_entry,subst_conjugation,
    subst_basis,subst_regRep,subst_colOfMat]
  ipra_scope i sh _
  ipra_rw [basis_at (sh s) hi] using [subst_matEq,subst_matMul]
  exact matEq_trans (conjugate_shift i hs hm) (matEq_symm (matEq_trans
    (regRep_congr_matEq (conjugate_col hs hm hi)) (regular_power _ hs hm)))

#print axioms involution
#print axioms conjugate_shift
#print axioms star

end LeanProofs.IPRA.Analysis.RationalCyclotomic
