import IPRADerivations.Foundations.PermutationIncidenceRead
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.LogicTactics

/-! A common envelope for all edges. At each site the mark is
positive precisely when some incoming or outgoing neighbor is active. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Foundations.PermutationIncidence.Neighbors

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev active (x : PTm n) := monus one (eqb x zero)
ipra_subst active

def flagBody : PTm 2 := active (entry (var 1) (var 0))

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

theorem marked_cap (x y : PTm n) (h : Γ ⊢[PRAAx] le (active x) y) :
    Γ ⊢[PRAAx] le (active x) (active y) := by
  unfold active
  ipra_by_cases e : y ≐ zero with *
  · ipra_rw [eqb_of_eq e,monus_self]
    exact le_congr (.eqRefl _) e h
  · ipra_rw [eqb_of_ne e,monus_zero]
    exact Common.monus_le_self _ _

theorem neighbor_le (M A B Q r s t i : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (r+r))
    (ht : Γ ⊢[PRAAx] entry (oppositeList M A B s r) i ≐ entry M t) :
    Γ ⊢[PRAAx] le (active (entry M t)) (active (entry (envelope M A B Q r) s)) := by
  apply marked_cap
  refine le_congr ?_ (envelope_at M A B Q r s hs).eqSymm
    (sum_term_le flagBody (x := oppositeList M A B s r) hi)
  ipra_eval [flagBody,subst_active,subst_entry]
  ipra_rw [ht] using [subst_active]

#print axioms envelope_at
#print axioms marked_cap
#print axioms neighbor_le

end LeanProofs.IPRA.Foundations.PermutationIncidence.Neighbors
