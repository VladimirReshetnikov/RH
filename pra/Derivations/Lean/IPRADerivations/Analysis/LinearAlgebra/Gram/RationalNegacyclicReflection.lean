import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicAlgebra

/-! # Conjugation reflects the exponent and squares to the identity -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open RationalBlockTriangular (matNeg subst_matNeg matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat stdCol subst_stdCol matMul_stdCol)
open private matNeg_neg from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j h t r u : PTm n}

open RationalStarAlgebraTraceForm (regRep regRep_neg regRep_congr_matEq)

theorem complement_lt (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] lt (monus h i) (h+h) :=
  lt_of_le_of_lt (Common.monus_le_self h i) (by ipra_le! with [hi])

theorem conjugate_col (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (colOfMat (conjugation h) i h) (matNeg (power h (monus h i)) h one) h one := by
  have sum := (add_assoc i (monus h i) h).eqSymm.eqTrans
    (congrAdd (eq_add_of_le (le_of_lt hi)).eqSymm (.eqRefl h))
  refine matEq_trans (reflect_col hi) ?_
  ipra_rw [inverse_sum sum] using [subst_matEq,subst_power]
  exact wrap _ (by ipra_le! with [hi])

theorem conjugate_action (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h) (stdCol h i) h h one)
      (matNeg (power h (monus h i)) h one) h one :=
  matEq_trans (matMul_stdCol _ _ _ _ hi) (conjugate_col hi)

theorem conjugate_regular (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (regRep (basis h) h (colOfMat (conjugation h) i h))
      (matNeg (shiftMatrix h (monus h i)) h h) h h :=
  matEq_trans (regRep_congr_matEq (conjugate_col hi))
    (matEq_trans (regRep_neg _ _ _) (matNeg_congr_matEq (regular_power (complement_lt hi))))

private theorem twice_at (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h)
      (matMul (conjugation h) (stdCol h i) h h one) h h one) (stdCol h i) h one := by
  have eq := (add_comm (monus h i) i).eqTrans (eq_add_of_le (le_of_lt hi)).eqSymm
  have sum := (add_assoc (monus h i) i h).eqSymm.eqTrans (congrAdd eq (.eqRefl h))
  have back := matEq_trans (reflect_power (complement_lt hi) sum) (wrap i (by ipra_le! with [hi]))
  exact matEq_trans (matMul_congr_right _ h h one (conjugate_action hi))
    (matEq_trans (matMul_neg_right _ _ h h one)
      (matEq_trans (matNeg_congr_matEq back)
        (matEq_trans (matNeg_neg _ h one) (matEq_of_eq (below hi)))))

theorem involution (h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h) (conjugation h) h h h) (identityMat h) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_stdCol,subst_conjugation,subst_identityMat]
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (twice_at hi) (matEq_symm (matMul_id_left _ _ one)))

#print axioms conjugate_regular
#print axioms involution

end LeanProofs.IPRA.Analysis.RationalNegacyclic
