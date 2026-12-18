import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Synthetic

/-!
# Evaluation of a synthetic quotient at a second node

For commuting nodes A and B, the quotient at A evaluated at B
multiplies A−B on the right to give P(A)−P(B). The coefficients
may be arbitrary square rational matrices.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalBlockTriangular (matMul_zero_left matMul_zero_right subst_matAdd)
open RationalCyclicAction (commutes subst_commutes)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_self matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m N X A B t : PTm n}

private def identityAt (m N X A B t : PTm n) :=
  matEq (matMul (point m N (deflate m N X A) B t) (matSub A B m m) m m m)
    (matSub (point m N X A t) (point m N X B t) m m) m m
ipra_subst identityAt [subst_matEq,subst_matMul,subst_point,subst_deflate,subst_matSub]

private theorem first_point (m X A B : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] identityAt m N X A B zero := by
  refine matEq_trans (matMul_congr_left _ _ _ _ (point_zero _ _ _ hN)) ?_
  exact matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (matEq_trans
    (matSub_congr_matEq (point_zero _ _ _ hN) (point_zero _ _ _ hN)) (matSub_self _ _ _)))

private theorem next_point (c : Γ ⊢[PRAAx] commutes A B m) (ht : Γ ⊢[PRAAx] lt t N)
    (prev : Γ ⊢[PRAAx] identityAt m N X A B t) : Γ ⊢[PRAAx] identityAt m N X A B (succ t) := by
  have hN := le_trans (Common.one_le_succ _) ht
  unfold identityAt
  ipra_rw [point_step m (deflate m N X A) B t hN,point_step m X A t hN,point_step m X B t hN,
    deflate_step m X A ht] using [subst_matEq,subst_matMul,subst_matAdd,subst_matSub]
  refine update_difference c ?_ prev
  exact matEq_trans (matMul_congr_right _ _ _ _ (matSub_self _ _ _))
    (matEq_trans (matMul_zero_right _ _ _ _) (matEq_symm (matSub_self _ _ _)))

private theorem point_identity (X k : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (c : Γ ⊢[PRAAx] commutes A B m) :
    Γ ⊢[PRAAx] le k N ⟶ identityAt m N X A B k := by
  ipra_binduct k using [subst_identityAt]
  · exact .impI (first_point _ _ _ _ hN.wk)
  · ipra_step [ih] with [c] using [subst_identityAt,subst_commutes]
    exact .impI (next_point c.wk Prf.hyp0 (ih.wk.impE (le_of_lt Prf.hyp0)))

theorem deflate_evaluation (X : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (c : Γ ⊢[PRAAx] commutes A B m) :
    Γ ⊢[PRAAx] matEq (matMul (point m N (deflate m N X A) B N) (matSub A B m m) m m m)
      (matSub (point m N X A N) (point m N X B N) m m) m m :=
  (point_identity X N hN c).impE (le_refl _)

#print axioms deflate_evaluation

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
