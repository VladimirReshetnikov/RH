import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicReflection

/-! # Conjugation acts on multiplication by every basis element -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open RationalBlockTriangular (matNeg subst_matNeg matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat stdCol subst_stdCol matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j h t r u : PTm n}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalStarAlgebraTraceForm (isStarAlg isStarAlgBasis regRep subst_regRep)

theorem reflected_sum (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] i + monus h j + (monus h i + j) ≐ h+h := by
  have eq := congrAdd (eq_add_of_le (le_of_lt hi)) (eq_add_of_le (le_of_lt hj))
  exact Prf.eqTrans (by ipra_ring) eq.eqSymm

private theorem conjugate_at (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    let A := shiftMatrix h i
    let C := conjugation h
    Γ ⊢[PRAAx] matEq (matMul C (matMul A (matMul C (stdCol h j) h h one) h h one) h h one)
      (matMul (matNeg (shiftMatrix h (monus h i)) h h) (stdCol h j) h h one) h one := by
  intro A C
  have bound : Γ ⊢[PRAAx] lt (i+monus h j) (h+h) :=
    le_congr (succ_add i _) (.eqRefl _) (Common.add_le_add hi (Common.monus_le_self h j))
  have middle := matEq_trans (matMul_congr_right A h h one (conjugate_action hj))
    (matEq_trans (matMul_neg_right _ _ _ _ _) (matNeg_congr_matEq (shift_power i (complement_lt hj))))
  have back := reflect_power bound (reflected_sum hi hj)
  exact matEq_trans (matMul_congr_right C h h one middle)
    (matEq_trans (matMul_neg_right _ _ _ _ _) (matEq_trans (matNeg_congr_matEq back)
      (matEq_symm (matEq_trans (matMul_neg_left _ _ _ _ _)
        (matNeg_congr_matEq (shift_basis (monus h i) hj))))))

theorem conjugate_shift (hi : Γ ⊢[PRAAx] lt i h) :
    let C := conjugation h
    Γ ⊢[PRAAx] matEq (matMul C (matMul (shiftMatrix h i) C h h h) h h h)
      (matNeg (shiftMatrix h (monus h i)) h h) h h := by
  dsimp only
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hi] using [subst_matEq,subst_matMul,subst_stdCol,subst_conjugation,
    subst_shiftMatrix,subst_matNeg]
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (matMul_assoc _ _ _ _ _ _ _)) (conjugate_at hi hj))

theorem star (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] isStarAlg (basis h) (stdCol h zero) (conjugation h) h := by
  refine .andI (algebra hh) (.andI (involution h) ?_)
  unfold isStarAlgBasis
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_entry,subst_conjugation,subst_basis,
    subst_regRep,subst_colOfMat]
  ipra_rw [basis_at hi] using [subst_matEq,subst_matMul]
  exact matEq_trans (conjugate_shift hi) (matEq_symm (conjugate_regular hi))

#print axioms conjugate_shift
#print axioms star

end LeanProofs.IPRA.Analysis.RationalNegacyclic
