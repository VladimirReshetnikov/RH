import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelList

/-! At most (1 + M + N) p^(N-1) words are lost.
Use the original power polynomial to bound the number of
linear blocks and allow a full block for every square degree. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count (p r M : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hm : Γ ⊢[PRAAx] le one M) :
    let A := amount p r M
    let B := pw p (succ r)
    Γ ⊢[PRAAx] le A B ⋏ le B (A+(one+M+succ r)*pw p r) := by
  have rem := remaining (Γ := Γ) products (pw p (succ r)) (capacity p r M) (pairT p (pairT r M))
  have room : Γ ⊢[PRAAx] le (capacity p r M) ((one+M+succ r)*pw p r) := by
    unfold capacity
    ipra_le 𝔞 (pw p r)*sl (roots_le p M hp hm)
  exact .andI rem.andE₁ (le_trans rem.andE₂ (add_le_add_left _ room))

theorem weighted (p r M : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hm : Γ ⊢[PRAAx] le one M) :
    let A := amount p r M
    let B := pw p (succ r)
    Γ ⊢[PRAAx] le (p*B) (p*A+(one+M+succ r)*B) := by
  have h := (count p r M hp hm).andE₂
  ipra_rw* [pw_succ] at h
  dsimp only
  ipra_rw* [pw_succ]
  ipra_le 𝔞 p*sl h

#print axioms count
#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
