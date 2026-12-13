import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetDirection

/-! A common envelope for all edges. At each site the mark is
positive precisely when some incoming or outgoing neighbor is marked. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalNullChoice (marked subst_marked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flagBody : PTm 2 := marked (entry (var 1) (var 0))

def flags (M A B s r : PTm n) :=
  ap2 (sumF flagBody) (r+r) (oppositeList M A B s r)
ipra_subst flags [subst_oppositeList]

def flagsBody : PTm 2 :=
  let y := sndT (var 1)
  flags (fstT (var 1)) (fstT (fstT y)) (sndT (fstT y)) (var 0) (sndT y)

def envelope (M A B Q r : PTm n) :=
  sequence flagsBody Q (pairT M (pairT (pairT A B) r))
ipra_subst envelope

theorem envelope_at (M A B Q r s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (envelope M A B Q r) s ≐ flags M A B s r := by
  refine (sequence_decode flagsBody hs).eqTrans ?_
  ipra_eval [flagsBody,subst_flags]

theorem marked_cap (x y : PTm n) (h : Γ ⊢[PRAAx] le (marked x) y) :
    Γ ⊢[PRAAx] le (marked x) (marked y) := by
  unfold marked
  ipra_by_cases e : y ≐ zero with *
  · ipra_rw [eqb_of_eq e,monus_self]
    exact le_congr (.eqRefl _) e h
  · ipra_rw [eqb_of_ne e,monus_zero]
    exact Common.monus_le_self _ _

theorem neighbor_le (M A B Q r s t i : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (r+r))
    (ht : Γ ⊢[PRAAx] entry (oppositeList M A B s r) i ≐ entry M t) :
    Γ ⊢[PRAAx] le (marked (entry M t)) (marked (entry (envelope M A B Q r) s)) := by
  apply marked_cap
  refine le_congr ?_ (envelope_at M A B Q r s hs).eqSymm
    (sum_term_le flagBody (x := oppositeList M A B s r) hi)
  ipra_eval [flagBody,subst_marked,subst_entry]
  ipra_rw [ht] using [subst_marked]

variable (a : FamilyNetwork n)

def opposite := envelope a.marks a.forward a.inverse a.Q a.r

def partner (u s : PTm n) := entry (entry a.forward u) s

theorem both_ends (s u : PTm n) (perm : Γ ⊢[PRAAx] a.permutation)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hu : Γ ⊢[PRAAx] lt u a.r) :
    let t := partner a u s
    Γ ⊢[PRAAx] lt t a.Q ⋏ le (marked (entry a.marks t)) (marked (entry (opposite a) s)) ⋏
      le (marked (entry a.marks s)) (marked (entry (opposite a) t)) := by
  intro t
  have r := site_map_at _ _ _ s (route_at _ _ _ _ u perm hu).andE₁ hs
  exact .andI r.andE₁ (.andI
    (neighbor_le _ _ _ _ _ _ _ _ hs (source_slot _ _ hu) (source_list _ _ _ _ _ _ hu))
    (neighbor_le _ _ _ _ _ _ _ _ r.andE₁ (partner_slot _ _ hu)
      (partner_list_at _ _ _ _ _ _ _ hu r.andE₂)))

#print axioms envelope_at
#print axioms marked_cap
#print axioms neighbor_le
#print axioms both_ends

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
