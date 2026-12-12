import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelRootCover

/-! Compare the number of accepted words to the orbit
population. The arithmetic count follows from the individual
vanishing and separation checks on least exponents. -/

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

theorem population_le (E W : PTm 2) (p m N x : PTm n)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (hn : Γ ⊢[PRAAx] le one N)
    (gen : Γ ⊢[PRAAx] realizes E W p m N x) :
    Γ ⊢[PRAAx] le (population p m N) (count E (pw p N) m x) := by
  refine le_trans ?_ (image_le (tags E) (pw p N) _ (pairT (pw p N) (pairT m x)))
  unfold population size Foundations.FilteredEnumeration.rank
  refine sum_le_params _ _ _ _ _ ?_
  ipra_enter [ha] with [q,hn,gen] using [subst_source,subst_params,subst_count,subst_realizes]
  rw [inst2_sgB,inst2_sgB]
  exact compare _ _ _ _ _ _ _ q hn gen

theorem count_primitive (E W : PTm 2) (p N x : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    let m := monus (pw p N) one
    (Γ ⊢[PRAAx] realizes E W p m N x) →
    (Γ ⊢[PRAAx] le (phi m) (N*count E (pw p N) m x)) := by
  intro m gen
  have q := eq_add_of_le (le_trans (le_trans Common.one_le_two hp) (le_base_pw hn))
  exact le_congr (population_exact p N hp hn).eqSymm (.eqRefl _)
    (mul_le_mul_left _ (population_le E W p m N x q hn gen))

#print axioms population_le
#print axioms count_primitive

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
