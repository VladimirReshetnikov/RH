import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelRootTags

/-! It suffices to supply a word for each least exponent.
The evaluation program need only distinguish that exponent
from smaller units on the supplied word. -/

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

def realizes (E W : PTm 2) (p m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ inst2 totBody (var 0) (Syn.shift m) ≐ one ⟶
    leader (Syn.shift p) (Syn.shift m) (Syn.shift N) (var 0) ≐ var 0 ⟶
    starts E (pw (Syn.shift p) (Syn.shift N)) (Syn.shift m) (Syn.shift x)
      (inst2 W (var 0) (Syn.shift x)) (var 0))

ipra_subst realizes [Syn.subst_shift,Syn.shift_subst]

theorem least_of_image (p m N a : PTm n) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] neg (inst2 (image canonical) a (source m (params p m N)) ≐ zero)) :
    Γ ⊢[PRAAx] lt a m ⋏ inst2 totBody a m ≐ one ⋏ leader p m N a ≐ a := by
  ipra_obtain ⟨hb,u,f⟩ := representative _ _ _ _ h
  have e := (canonical_at _ _ _ _).eqSymm.eqTrans f
  ipra_obtain ⟨small,g,fix⟩ := leader_unit _ _ _ _ q hn hb u
  ipra_rw [e] at small
  ipra_rw [e] at fix using [subst_leader]
  refine .andI small (.andI ?_ fix)
  have t : Γ ⊢[PRAAx] inst2 totBody (leader p m N (first canonical m (params p m N) a)) m ≐ one := by
    rw [inst2_tot]
    exact eqb_of_eq g
  exact (congrInst2 totBody e.eqSymm (.eqRefl _)).eqTrans t

theorem contains (E W : PTm 2) (p m N x a : PTm n)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (hn : Γ ⊢[PRAAx] le one N)
    (gen : Γ ⊢[PRAAx] realizes E W p m N x)
    (h : Γ ⊢[PRAAx] neg (inst2 (image canonical) a (source m (params p m N)) ≐ zero)) :
    Γ ⊢[PRAAx] includes E (pw p N) m x a ≐ one := by
  ipra_obtain ⟨ha,u,f⟩ := least_of_image p m N a q hn h
  ipra_specialize gen at a as ok with [ha,u,f] using [realizes,subst_starts,subst_leader]
  exact has_tag _ _ _ _ _ _ ha u ok

theorem compare (E W : PTm 2) (p m N x a : PTm n)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (hn : Γ ⊢[PRAAx] le one N)
    (gen : Γ ⊢[PRAAx] realizes E W p m N x) :
    Γ ⊢[PRAAx] le (Signum.sg (inst2 (image canonical) a (source m (params p m N))))
      (Signum.sg (includes E (pw p N) m x a)) := by
  ipra_cases (eq_or_ne (inst2 (image canonical) a (source m (params p m N))) zero)
    as [miss,yes] with [q,hn,gen]
  · exact le_congr (sg_of_zero miss).eqSymm (.eqRefl _) (zero_le _)
  · have e := sg_of_ne (SpreadSingular.nz_of_one (contains E W p m N x a q hn gen yes))
    exact le_congr (sg_of_ne yes).eqSymm e.eqSymm (le_refl _)

#print axioms least_of_image
#print axioms contains
#print axioms compare

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
