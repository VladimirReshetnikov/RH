import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction
import IPRADerivations.Foundations.BoundedInduction

/-! # Appending the last factor of a cyclic product

Applying the action moves each factor forward by one step. At a
period the last factor returns to X, so the entire product is fixed.
This argument also applies to a zero input. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra
open RationalSelectedTests (algMul_left_comm)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg algMul subst_algMul
  regRep regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d X j k : PTm n}

private theorem fixed_zero (E X : PTm n) (u : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one) :
    Γ ⊢[PRAAx] matEq (matMul S (orbitProduct E e S d X zero) d d one)
      (orbitProduct E e S d X zero) d one := by
  have z := orbitProduct_zero (Γ := Γ) E e S d X
  exact ipra_chain matEq_trans [matMul_congr_right S d d one z,u,matEq_symm z]

private theorem rotate (c : Γ ⊢[PRAAx] isCommRatAlg E e d) (h : Γ ⊢[PRAAx] respects E S d)
    (step : Γ ⊢[PRAAx] matEq (orbitProduct E e S d X (succ j))
      (algMul E d (matMul (power S d j) X d d one) (orbitProduct E e S d X j)) d one) :
    Γ ⊢[PRAAx] matEq (matMul S (orbitProduct E e S d X (succ j)) d d one)
      (algMul E d (matMul (power S d (succ j)) X d d one)
        (matMul S (orbitProduct E e S d X j) d d one)) d one := by
  let Z := orbitProduct E e S d X j
  have advance : Γ ⊢[PRAAx] matEq (matMul S (matMul (power S d j) X d d one) d d one)
      (matMul (power S d (succ j)) X d d one) d one :=
    matMul_replace_left X one (matEq_symm (matEq_of_eq (power_succ S d j)))
  exact ipra_chain matEq_trans [
    matMul_congr_right S d d one step,
    respects_at c h (matMul (power S d j) X d d one) Z,
    matMul_congr_left (matMul S Z d d one) d d one (regRep_congr_matEq (E := E) advance)]

theorem orbitProduct_step (X j : PTm n) (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] respects E S d) (u : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d X (succ j))
      (algMul E d (matMul (power S d j) X d d one) (orbitProduct E e S d X j)) d one := by
  ipra_binduct j using [subst_matEq,subst_orbitProduct,subst_algMul,subst_matMul,subst_power]
  · have id := matEq_trans (matMul_congr_left X d d one (matEq_of_eq (power_zero (Γ := Γ) S d)))
      (matMul_id_left X d one)
    exact matEq_trans (orbitProduct_succ E e S d X zero)
      (matEq_matMul (regRep_congr_matEq (E := E) (matEq_symm id)) (fixed_zero E X u))
  · ipra_step [ih] with [c,h] using [subst_isCommRatAlg,subst_respects,subst_matEq,
      subst_orbitProduct,subst_algMul,subst_matMul,subst_power]
    ipra_scope i _ _ shifting [E,e,S,d,X]
    let T := matMul (power S' d' (succ i)) X' d' d' one
    exact ipra_chain matEq_trans [
      orbitProduct_succ E' e' S' d' X' (succ i),
      matMul_congr_right (regRep E' d' X') d' d' one (rotate c h ih),
      algMul_left_comm c X' T (matMul S' (orbitProduct E' e' S' d' X' i) d' d' one),
      matMul_congr_right (regRep E' d' T) d' d' one (matEq_symm (orbitProduct_succ E' e' S' d' X' i))]

theorem orbitProduct_fixed (X : PTm n) (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] respects E S d) (u : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one)
    (period : Γ ⊢[PRAAx] matEq (power S d k) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (matMul S (orbitProduct E e S d X k) d d one)
      (orbitProduct E e S d X k) d one := by
  ipra_rcases zero_or_succ k as z | pos with [c,h,u,period]
  · ipra_rw [z] using [subst_matEq,subst_matMul,subst_orbitProduct]
    exact fixed_zero E X u
  ipra_rw [pos] at period using [subst_matEq,subst_power]
  ipra_rw [pos] using [subst_matEq,subst_matMul,subst_orbitProduct]
  have last := matEq_trans (matMul_congr_left X d d one period) (matMul_id_left X d one)
  exact ipra_chain matEq_trans [
    rotate c h (orbitProduct_step X (pred k) c h u),
    matMul_congr_left (matMul S (orbitProduct E e S d X (pred k)) d d one) d d one
      (regRep_congr_matEq (E := E) last),
    matEq_symm (orbitProduct_succ E e S d X (pred k))]

#print axioms orbitProduct_step
#print axioms orbitProduct_fixed

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
