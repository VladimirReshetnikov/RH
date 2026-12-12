import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelExhaust

/-! The range of the block addresses is full. The number
of unit orbits therefore satisfies the exact totient formula. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

theorem address_hit (p m N k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (hn : Γ ⊢[PRAAx] le one N) (hk : Γ ⊢[PRAAx] lt k (N*population p m N)) :
    Γ ⊢[PRAAx] inst2 (listed (key canonical)) k (pairT (phi m) (args p m N (params p m N))) ≐ one := by
  ipra_obtain ⟨hi,e⟩ := exhaust p m N k hp q hn hk
  have h := lt_congr (.eqRefl _) (mul_comm _ _) hk
  exact hit _ _ _ _ _ hi ((key_at _ _ _ _ _ _).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans
      (Division.div_mod_of_lt (Foundations.MixedRadix.pos_of_lt h) h).andE₂))

theorem full_range (p m N : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] size (listed (key canonical)) (N*population p m N)
      (pairT (phi m) (args p m N (params p m N))) ≐ N*population p m N := by
  unfold size Foundations.FilteredEnumeration.rank
  refine .eqTrans ?_ (sum_one_body _ zero)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,q,hn] using [subst_args,subst_params,subst_population,phi]
  rw [inst2_sgB, show inst2 (one : PTm 2) (var 0 : PTm (n+1)) zero = one by simp [inst2]]
  exact sg_of_ne (SpreadSingular.nz_of_one (address_hit _ _ _ _ hp q hn hk))

theorem population_exact (p N : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    let m := monus (pw p N) one
    Γ ⊢[PRAAx] phi m ≐ N*population p m N := by
  have q := eq_add_of_le (le_trans (le_trans Common.one_le_two hp) (le_base_pw hn))
  exact le_antisymm (population_bound _ _ hp hn)
    (le_congr (full_range _ _ _ hp q hn) (.eqRefl _) (image_le _ _ _ _))

#print axioms address_hit
#print axioms full_range
#print axioms population_exact

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
