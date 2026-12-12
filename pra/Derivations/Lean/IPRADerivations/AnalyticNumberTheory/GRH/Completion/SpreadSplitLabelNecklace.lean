import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelLeader

/-! Count the actual orbits of the units modulo p^N − 1.
The labels here are least exponents. No choice of an extension
field or coordinates for a polynomial is needed for this count. -/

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

def canonical : PTm 2 :=
  leader (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def params (p m N : PTm n) := pairT p (pairT m N)
def population (p m N : PTm n) := size (image canonical) (pw p N) (source m (params p m N))

ipra_subst params
ipra_subst population

theorem canonical_at (p m N a : PTm n) :
    Γ ⊢[PRAAx] inst2 canonical a (params p m N) ≐ leader p m N a := by
  unfold params
  ipra_eval [canonical,subst_leader]

theorem unit_of_bit (a m : PTm n) (u : Γ ⊢[PRAAx] inst2 totBody a m ≐ one) :
    Γ ⊢[PRAAx] gcd a m ≐ one := by
  rw [inst2_tot] at u
  exact eq_of_eqb u

theorem canonical_covers (p m N : PTm n)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] covers canonical p m N (params p m N) := by
  unfold covers
  ipra_enter [ha,u] with [q,hn] using [subst_params,subst_covered]
  ipra_scope a sh Δ shifting [p,m,N]
  have e := canonical_at (Γ := Δ) p' m' N' a
  have h := (leader_at p' m' N' a hn ha).andE₁
  have bound : Δ ⊢[PRAAx] le m' (pw p' N') := le_congr (.eqRefl _) q.eqSymm (le_add_left _ _)
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (lt_of_lt_of_le h bound)) ?_
  have hit := appears canonical m' (params p' m' N') a ha (unit_of_bit _ _ u)
  ipra_obtain ⟨hb,_,f⟩ := representative canonical _ _ _ (SpreadSingular.nz_of_one hit)
  exact (leader_iff _ _ _ _ _ q hn hb ha).andE₁.impE
    ((canonical_at _ _ _ _).eqSymm.eqTrans (f.eqTrans e))

theorem population_bound (p N : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    let m := monus (pw p N) one
    Γ ⊢[PRAAx] le (phi m) (N*population p m N) := by
  have q := eq_add_of_le (le_trans (le_trans Common.one_le_two hp) (le_base_pw hn))
  exact image_bound _ _ _ _ _ (canonical_covers p _ N q hn)

theorem population_rate (p N : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    let m := monus (pw p N) one
    Γ ⊢[PRAAx] le (pw p N) (PrimeFactors.block p N*population p m N) :=
  PrimeFactors.primitive_rate p N _ hp hn (population_bound _ _ hp hn)

#print axioms canonical_covers
#print axioms population_bound
#print axioms population_rate

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
