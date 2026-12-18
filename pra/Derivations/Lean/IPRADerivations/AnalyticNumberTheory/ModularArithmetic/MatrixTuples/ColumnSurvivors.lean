import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCounts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularEnumeration
import IPRADerivations.Foundations.FilteredRetraction

/-! # The exact order of the single-place general linear group

Pass in both directions between the ordinary tuple enumeration
and the packing by independent columns. The enumeration need
not order these two presentations in the same way. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadKrylov (args subst_args)
open SpreadSingular
open LeanProofs.IPRA.Foundations.FilteredEnumeration (eqK_ne eq_of_eqK rank_le_of_retraction retracts)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A : PTm n}

private def toTuple : PTm 2 := matrix (fstT (var 1)) (fstT (sndT (var 1))) (var 0)

private def toWord : PTm 2 := code (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)

private theorem tuple_at (p N t : PTm n) :
    Γ ⊢[PRAAx] inst2 toTuple t (data p N N) ≐ matrix p N t := by
  unfold data
  ipra_eval [toTuple,subst_matrix]

private theorem word_at (p N A : PTm n) :
    Γ ⊢[PRAAx] inst2 toWord A (args p N one zero) ≐ code p N A := by
  unfold args
  ipra_eval [toWord,subst_code]

theorem pass_of_independent (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] independent p N A zero N) :
    Γ ⊢[PRAAx] neg (inst2 (opposite rejects) A (args p N one zero) ≐ zero) := by
  have r : Γ ⊢[PRAAx] regular p N one A := by
    unfold regular
    ipra_enter [hl] with [h] using [subst_regularAt,subst_independent]
    ipra_rw [le_antisymm (Order.le_of_lt_succ hl) (zero_le _)] using [subst_regularAt]
    exact h
  apply eqK_ne rejects zero
  simpa [inst2] using zero_of_regular _ _ _ zero _ hp r

theorem independent_of_pass (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] neg (inst2 (opposite rejects) A (args p N one zero) ≐ zero)) :
    Γ ⊢[PRAAx] independent p N A zero N := by
  have ok : Γ ⊢[PRAAx] inst2 rejects A (args p N one zero) ≐ zero := by
    simpa [inst2] using eq_of_eqK rejects zero h
  have r := (criterion p N one zero A hp.andE₁ hp).andE₁.impE ok
  have hl : Γ ⊢[PRAAx] lt zero one := le_refl _
  change Γ ⊢[PRAAx] regularAt p N A zero
  ipra_elim r at zero with [hl] using [regular,subst_regularAt]

theorem survivors_eq_count (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] survivors p N one ≐ count p N N := by
  unfold survivors amount size count
  refine le_antisymm ?_ ?_
  · let param : PTm 1 := data (fstT (fstT (var 0))) (sndT (fstT (var 0))) (sndT (fstT (var 0)))
    have par : Γ ⊢[PRAAx] inst1 param (args p N one zero) ≐ data p N N := by
      unfold param args data inst1
      ipra_eval
    refine rank_le_of_retraction (F := toWord) (G := toTuple) par ?_
    unfold retracts
    ipra_enter [ha,ok] with [hp,hn] using [Fermat.subst_prime,subst_args,subst_volume,subst_data]
    ipra_rw [word_at,tuple_at] using [subst_inst2,subst_code,subst_matrix]
    have eq := matrix_code hp.andE₁ hn ha
    refine .andI (code_lt _ hp.andE₁ hn) (.andI (nz_of_one (kept ?_)) eq)
    ipra_rw [eq] using [subst_independent]
    exact independent_of_pass hp ok
  · let param : PTm 1 := args (fstT (var 0)) (fstT (sndT (var 0))) one zero
    have par : Γ ⊢[PRAAx] inst1 param (data p N N) ≐ args p N one zero := by
      unfold param data args inst1
      ipra_eval
    refine rank_le_of_retraction (F := toTuple) (G := toWord) par ?_
    unfold retracts
    ipra_enter [ht,ok] with [hp,hn] using [Fermat.subst_prime,subst_args,subst_volume,subst_data]
    ipra_rw [tuple_at,word_at] using [subst_inst2,subst_code,subst_matrix]
    exact .andI (matrix_lt _ hp.andE₁ hn)
      (.andI (pass_of_independent hp.andE₁ (of_kept ok)) (code_matrix hp.andE₁ hn ht))

theorem survivors_product (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] survivors p N one ≐ ap2 (prodF choicesBody) N (pairT p N) :=
  (survivors_eq_count hp hn).eqTrans (count_product hp (le_refl _))

#print axioms survivors_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
