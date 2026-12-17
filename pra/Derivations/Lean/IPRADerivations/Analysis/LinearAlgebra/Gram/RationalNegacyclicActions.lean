import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicTables

/-! # Action of the shifts and involution on signed powers -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open RationalBlockTriangular (matNeg subst_matNeg matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat stdCol subst_stdCol matMul_stdCol)
open private matNeg_neg from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j h t r u : PTm n}

theorem shift_basis (t : PTm n) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h t) (stdCol h j) h h one) (power h (t+j)) h one :=
  matEq_trans (matMul_stdCol _ _ _ _ hj) (shift_col t hj)

theorem split_high (hi : Γ ⊢[PRAAx] le h i) (bound : Γ ⊢[PRAAx] lt i (h+h)) :
    Γ ⊢[PRAAx] (i ≐ monus i h+h) ⋏ lt (monus i h) h := by
  have e := (eq_add_of_le hi).eqTrans (add_comm _ _)
  exact .andI e (by ipra_le! with [e,bound])

private theorem shift_high (t : PTm n) (hr : Γ ⊢[PRAAx] lt r h) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h t) (power h (r+h)) h h one)
      (power h (t+(r+h))) h one := by
  have hh : Γ ⊢[PRAAx] le one h := by ipra_le! with [hr]
  have low := matEq_trans (matMul_congr_right (shiftMatrix h t) h h one
    (matEq_of_eq (below hr))) (shift_basis t hr)
  ipra_rw [← add_assoc t r h] using [subst_matEq,subst_power]
  exact matEq_trans (matMul_congr_right _ h h one (wrap r hh))
    (matEq_trans (matMul_neg_right _ _ h h one)
      (matEq_trans (matNeg_congr_matEq low) (matEq_symm (wrap (t+r) hh))))

theorem shift_power (t : PTm n) (hj : Γ ⊢[PRAAx] lt j (h+h)) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h t) (power h j) h h one) (power h (t+j)) h one := by
  ipra_rcases lt_or_le j h as low | high with [hj]
  · exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_of_eq (below low))) (shift_basis t low)
  have split := split_high high hj
  ipra_rw [split.andE₁] using [subst_matEq,subst_matMul,subst_power]
  exact shift_high t split.andE₂

theorem inverse_sum (e : Γ ⊢[PRAAx] j+u ≐ h+h) :
    Γ ⊢[PRAAx] inverseIndex h j ≐ u :=
  Common.monus_of_eq e.eqSymm

theorem reflect_basis (hj : Γ ⊢[PRAAx] lt j h) (e : Γ ⊢[PRAAx] j+u ≐ h+h) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h) (stdCol h j) h h one) (power h u) h one := by
  refine matEq_trans (matMul_stdCol _ _ _ _ hj) (matEq_trans (reflect_col hj) (matEq_of_eq ?_))
  ipra_rw [inverse_sum e] using [subst_power]

private theorem reflect_high (hr : Γ ⊢[PRAAx] lt r h) (e : Γ ⊢[PRAAx] r+u ≐ h) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h) (power h (r+h)) h h one) (power h u) h one := by
  have hh : Γ ⊢[PRAAx] le one h := by ipra_le! with [hr]
  have sum := (add_assoc r u h).eqSymm.eqTrans (congrAdd e (.eqRefl h))
  have low := matEq_trans (matMul_congr_right (conjugation h) h h one
    (matEq_of_eq (below hr))) (matEq_trans (reflect_basis hr sum) (wrap u hh))
  exact matEq_trans (matMul_congr_right _ h h one (wrap r hh))
    (matEq_trans (matMul_neg_right _ _ h h one)
      (matEq_trans (matNeg_congr_matEq low) (matNeg_neg _ h one)))

theorem reflect_power (ht : Γ ⊢[PRAAx] lt t (h+h)) (e : Γ ⊢[PRAAx] t+u ≐ h+h) :
    Γ ⊢[PRAAx] matEq (matMul (conjugation h) (power h t) h h one) (power h u) h one := by
  ipra_rcases lt_or_le t h as low | high with [ht,e]
  · exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_of_eq (below low))) (reflect_basis low e)
  have split := split_high high ht
  have sum := add_left_cancel (((add_assoc h (monus t h) u).eqSymm.eqTrans
    (congrAdd (eq_add_of_le high).eqSymm (.eqRefl u))).eqTrans e)
  ipra_rw [split.andE₁] using [subst_matEq,subst_matMul,subst_power]
  exact reflect_high split.andE₂ sum

#print axioms shift_power
#print axioms reflect_power

end LeanProofs.IPRA.Analysis.RationalNegacyclic
