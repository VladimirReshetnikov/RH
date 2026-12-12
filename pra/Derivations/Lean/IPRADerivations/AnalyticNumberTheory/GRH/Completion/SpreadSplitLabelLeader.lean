import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelCycle

/-! Canonical representatives for conjugacy of exponents.
The least residue in an orbit agrees for two inputs exactly
when one is a rotation of the other. -/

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

theorem orbit_trans (p m N a b c : PTm n)
    (q : Γ ⊢[PRAAx] pw p N ≐ one+m) (ha : Γ ⊢[PRAAx] lt a m)
    (h : Γ ⊢[PRAAx] orbit p m N a b) (k : Γ ⊢[PRAAx] orbit p m N b c) :
    Γ ⊢[PRAAx] orbit p m N a c := by
  ipra_obtain ⟨hi,e⟩ := slot_at _ _ _ _ _ h
  ipra_obtain ⟨hj,f⟩ := slot_at _ _ _ _ _ k
  have r := rotate_add p m a (slot p m N a b) (slot p m N b c) (lt_of_le_of_lt (zero_le _) ha)
  ipra_rw [e,f] at r using [subst_rotate]
  have g := orbit_add _ _ _ _ _ _ q ha (le_of_lt hi) hj
  ipra_rw [r.eqSymm] at g using [subst_orbit]
  exact g

def leader (p m N a : PTm n) :=
  wit (listed rotations) m (pairT N (pairT p (pairT m a)))
ipra_subst leader [wit]

theorem leader_at (p m N a : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt a m) :
    let b := leader p m N a
    Γ ⊢[PRAAx] lt b m ⋏ orbit p m N a b := by
  have h := ex_intro (listed rotations) (SpreadSingular.nz_of_one (orbit_refl p m N a hn ha)) ha
  ipra_obtain ⟨hb,ne⟩ := ex_elim _ h
  ipra_obtain ⟨hj,e⟩ := lookup rotations N (pairT p (pairT m a)) (leader p m N a) ne
  exact .andI hb (hit rotations _ _ _ _ hj e)

theorem least (p m N a b : PTm n) (h : Γ ⊢[PRAAx] orbit p m N a b) :
    Γ ⊢[PRAAx] le (leader p m N a) b := by
  ipra_cases (lt_or_le b (leader p m N a)) as [small,ok] with [h]
  · exact one_ne_zero _ (h.eqSymm.eqTrans (Foundations.BoundedReflection.ex_least _ small))
  · exact ok

theorem leader_iff (p m N a b : PTm n) (q : Γ ⊢[PRAAx] pw p N ≐ one+m)
    (hn : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] (leader p m N a ≐ leader p m N b ⟶ orbit p m N a b) ⋏
      (orbit p m N a b ⟶ leader p m N a ≐ leader p m N b) := by
  have x := (leader_at p m N a hn ha).andE₂
  have y := (leader_at p m N b hn hb).andE₂
  refine .andI ?_ ?_
  · ipra_enter [e] with [q,ha,hb,x,y]
    ipra_rw [e] at x using [subst_orbit]
    exact orbit_trans _ _ _ _ _ _ q ha x (reverse _ _ _ _ _ q hb y)
  · ipra_enter [h] with [q,ha,hb,x,y]
    exact le_antisymm (least _ _ _ _ _ (orbit_trans _ _ _ _ _ _ q ha h y))
      (least _ _ _ _ _ (orbit_trans _ _ _ _ _ _ q hb (reverse _ _ _ _ _ q ha h) x))

#print axioms orbit_trans
#print axioms leader_at
#print axioms least
#print axioms leader_iff

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
