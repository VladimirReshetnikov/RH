import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelLevel

/-! Index the units modulo m using the very test in
Euler's totient. Use these indices as the domain of a list
of polynomial words, one for each primitive exponent. -/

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

def exponent (m i : PTm n) := sel totBody i m m
ipra_subst exponent [sel,wit]

theorem unit_count (m : PTm n) : Γ ⊢[PRAAx] size totBody m m ≐ phi m := by
  unfold size Foundations.FilteredEnumeration.rank phi
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi]
  rw [inst2_sgB,inst2_tot]
  ipra_cases (eq_or_ne (gcd (var 0) (Syn.shift m)) one) as [e,e]
  · have b := eqb_of_eq e
    exact (sg_of_ne (SpreadSingular.nz_of_one b)).eqTrans b.eqSymm
  · have b := eqb_of_ne e
    exact (sg_of_zero b).eqTrans b.eqSymm

theorem unit_at (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi m)) :
    let a := exponent m i
    Γ ⊢[PRAAx] lt a m ⋏ gcd a m ≐ one ⋏ size totBody a m ≐ i := by
  ipra_obtain ⟨ha,b,r⟩ := sel_spec totBody (lt_congr (.eqRefl _) (unit_count m).eqSymm hi)
  rw [inst2_tot] at b
  exact .andI ha (.andI (eq_of_eqb (le_antisymm (eqb_le_one _ _) (OrderTactics.one_le_of_ne_zero b))) r)

theorem unit_rank (m a : PTm n) (ha : Γ ⊢[PRAAx] lt a m) (u : Γ ⊢[PRAAx] gcd a m ≐ one) :
    let i := size totBody a m
    Γ ⊢[PRAAx] lt i (phi m) ⋏ exponent m i ≐ a := by
  have ok : Γ ⊢[PRAAx] neg (inst2 totBody a m ≐ zero) := by
    rw [inst2_tot]
    exact SpreadSingular.nz_of_one (eqb_of_eq u)
  exact .andI (lt_congr (.eqRefl _) (unit_count m) (rank_lt_size _ ha ok)) (sel_rank _ ha ok)

def words (F : PTm 2) : PTm 2 :=
  inst2 F (exponent (fstT (var 1)) (var 0)) (sndT (var 1))

def source (m x : PTm n) := pairT (phi m) (pairT m x)
ipra_subst source [phi]

theorem words_at (F : PTm 2) (m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (words F) i (pairT m x) ≐ inst2 F (exponent m i) x := by
  ipra_eval [words,subst_inst2,subst_exponent]
  refine congrInst2 F ?_ ?_
  · ipra_pair_simp using [subst_exponent]
  · ipra_pair_simp

#print axioms unit_count
#print axioms unit_at
#print axioms unit_rank
#print axioms words_at

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
