import IPRADerivations.Foundations.HighDigitSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFibers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTest

/-! # Number of possible next columns

Precisely p^i vectors are excluded for a fixed independent list
of i columns. For a dependent list every extension is dependent. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open SpreadKrylov (args subst_args)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append)
open LeanProofs.IPRA.Foundations.HighDigitSum (terms high_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i t v : PTm n}

private theorem partition (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (h : Γ ⊢[PRAAx] independent p N (matrix p N t) zero i) :
    Γ ⊢[PRAAx] fiber p N (matrix p N t) i v +
      sg (inst2 keep (append (pw p N) i t v) (data p N (succ i))) ≐ one := by
  ipra_cases (lt_or_le zero (fiber p N (matrix p N t) i v)) as [pos,small] with [hp,hi,ht,hv,h]
  · have e := le_antisymm (fiber_le_one v hp.andE₁ (le_of_lt hi) h) pos
    refine (congrAdd e (sg_of_zero ?_)).eqTrans (add_zero _)
    ipra_cases (eq_or_ne (inst2 keep (append (pw p N) i t v) (data p N (succ i))) zero)
      as [eq,ne] with [hp,hi,ht,hv,pos]
    · exact eq
    have no := (append_read hp.andE₁ hi ht hv (of_kept ne)).andE₂
    exact lt_irrefl _ _ (lt_congr (.eqRefl _) (zero_of_outside no) pos)
  have z := le_antisymm small (zero_le _)
  have ok := append_make hp hi ht hv h (outside_of_zero z)
  exact (congrAdd z (sg_of_ne (nz_of_one (kept ok)))).eqTrans (zero_add _)

theorem choices (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) :
    Γ ⊢[PRAAx] ap2 (sumF (colB (terms (sgB keep)))) (pw p N)
      (pairT t (pairT (pw (pw p N) i) (data p N (succ i)))) ≐
      monus (pw p N) (pw p i) * sg (inst2 keep t (data p N i)) := by
  ipra_cases (eq_or_ne (inst2 keep t (data p N i)) zero) as [bad,ok] with [hp,hi,ht]
  · refine Prf.eqTrans ?_ (mul_eq_zero_of_right (sg_of_zero bad)).eqSymm
    refine (SumTactics.sum_const_of _ _ zero _ ?_).eqTrans (mul_zero _)
    ipra_enter [hv] with [hp,hi,ht,bad] using [Fermat.subst_prime,subst_data]
    refine (high_at _ _ _ _ _).eqTrans ?_
    rw [inst2_sgB]
    apply sg_of_zero
    ipra_scope v sh Δ shifting [p,N,i,t]
    ipra_cases (eq_or_ne (inst2 keep (append (pw p' N') i' t' v) (data p' N' (succ i'))) zero)
      as [eq,ne] with [hp,hi,ht,hv,bad]
    · exact eq
    exact .botE _ ((nz_of_one (kept (append_read hp.andE₁ hi ht hv (of_kept ne)).andE₁)).impE bad)
  have h := of_kept ok
  refine Prf.eqTrans ?_ ((congrMul (.eqRefl _) (sg_of_ne ok)).eqTrans (Common.mul_one_right _)).eqSymm
  refine Foundations.FiberComplement.sum_complement actionBody _ _ _ (args p N (matrix p N t) zero) _ ?_ ?_
  · ipra_enter [_hu] with [hp] using [Fermat.subst_prime,subst_args,subst_matrix]
    exact lt_congr (action_at _ _ _ _ _).eqSymm (.eqRefl _) (act_lt _ _ _ _ _ hp.andE₁)
  ipra_enter [hv] with [hp,hi,ht,h] using
    [Fermat.subst_prime,subst_args,subst_matrix,subst_data,subst_independent]
  refine (congrAdd (.eqRefl _) (high_at _ _ _ _ _)).eqTrans ?_
  rw [inst2_sgB]
  exact partition hp hi ht hv h

#print axioms choices

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
