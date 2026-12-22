import IPRADerivations.Foundations.PermutationIncidenceCounts
import IPRADerivations.Foundations.PermutationTables
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.SequenceEvaluation

/-! # Exchanging two vertex labels along a family of permutations

A forward exchange also works backwards. In particular the list of
all neighbors, in either direction, reads the same opposite label.
For a nonempty family the support of its count agrees with that label. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Foundations.PermutationIncidence

open_ipra
open MasterCertificate (entry subst_entry sequence subst_sequence)
open SequenceEvaluation (map_at applyEntry)
open SequenceComposition (entry_congr)
open PermutationTables (routes route_at site_map_at)
open Neighbors (envelope envelope_at flags active subst_active)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exchanges (T M U Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    (entry (Syn.shift M) (entry (Syn.shift T) (var 0)) ≐ entry (Syn.shift U) (var 0) ⋏
      entry (Syn.shift U) (entry (Syn.shift T) (var 0)) ≐ entry (Syn.shift M) (var 0)))

def exchangeFamily (A M U Q r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift r) ⟶
    exchanges (entry (Syn.shift A) (var 0)) (Syn.shift M) (Syn.shift U) (Syn.shift Q))

ipra_subst exchanges [subst_entry,Syn.subst_shift,Syn.shift_subst]
ipra_subst exchangeFamily [subst_entry,subst_exchanges,Syn.subst_shift,Syn.shift_subst]

theorem exchanges_at {T M U Q s : PTm n} (swap : Γ ⊢[PRAAx] exchanges T M U Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry M (entry T s) ≐ entry U s ⋏ entry U (entry T s) ≐ entry M s := by
  ipra_elim swap at s with [hs] using [exchanges,subst_entry]

theorem exchange_at {A M U Q r u : PTm n} (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q r)
    (hu : Γ ⊢[PRAAx] lt u r) : Γ ⊢[PRAAx] exchanges (entry A u) M U Q := by
  ipra_elim swap at u with [hu] using [exchangeFamily,subst_exchanges,subst_entry]

/-- Applying the same pointwise function to the two labels preserves exchange. -/
theorem map_exchange (f : PTm 2) (x : PTm n) {A B M U Q r : PTm n}
    (perm : Γ ⊢[PRAAx] routes A B Q r) (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q r) :
    Γ ⊢[PRAAx] exchangeFamily A (sequence (applyEntry f) Q (pairT M x))
      (sequence (applyEntry f) Q (pairT U x)) Q r := by
  unfold exchangeFamily
  ipra_enter [hu] with [perm,swap] using [PermutationTables.subst_routes,subst_exchangeFamily,
    subst_sequence,subst_exchanges,subst_entry]
  have e := exchange_at swap hu
  have range := (route_at _ _ _ _ _ perm hu).andE₁
  unfold exchanges
  ipra_enter [hs] with [e,range] using [subst_exchanges,PermutationTables.subst_siteMap,
    subst_sequence,subst_entry]
  have ht := (site_map_at _ _ _ _ range hs).andE₁
  have ets := exchanges_at e hs
  exact .andI
    ((map_at f _ _ _ _ ht).eqTrans ((congrInst2 f ets.andE₁ (.eqRefl _)).eqTrans
      (map_at f _ _ _ _ hs).eqSymm))
    ((map_at f _ _ _ _ ht).eqTrans ((congrInst2 f ets.andE₂ (.eqRefl _)).eqTrans
      (map_at f _ _ _ _ hs).eqSymm))

theorem opposite_exchange {A B M U Q r s i : PTm n}
    (perm : Γ ⊢[PRAAx] routes A B Q r) (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q r)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (r+r)) :
    Γ ⊢[PRAAx] entry (oppositeList M A B s r) i ≐ entry U s := by
  ipra_rcases lt_or_le i r as left | right with [perm,swap,hs,hi]
  · exact (source_list _ _ _ _ _ _ left).eqTrans (exchanges_at (exchange_at swap left) hs).andE₁
  · have hu := Order.monus_lt_of_le_of_lt_add right hi
    have back := site_map_at _ _ _ s (route_at _ _ _ _ _ perm hu).andE₂ hs
    have e := (exchanges_at (exchange_at swap hu) back.andE₁).andE₂
    exact (entry_congr (.eqRefl _) (eq_add_of_le right)).eqTrans
      ((partner_list _ _ _ _ _ _ hu).eqTrans (e.eqSymm.eqTrans (entry_congr (.eqRefl _) back.andE₂)))

theorem flags_exchange {A B M U Q r s : PTm n}
    (perm : Γ ⊢[PRAAx] routes A B Q r) (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q r)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] flags M A B s r ≐ (r+r)*active (entry U s) := by
  refine SumTactics.sum_const_of Neighbors.flagBody _ _ _ ?_
  ipra_enter [hi] with [perm,swap,hs] using [PermutationTables.subst_routes,subst_exchangeFamily,
    subst_oppositeList,subst_active,subst_entry]
  ipra_eval [Neighbors.flagBody,subst_active,subst_entry]
  ipra_rw [opposite_exchange perm swap hs hi] using [subst_active]

theorem envelope_exchange {A B M U Q r s : PTm n}
    (perm : Γ ⊢[PRAAx] routes A B Q r) (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q r)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] active (entry (envelope M A B Q r) s) ≐ active (entry U s) := by
  have sum := (envelope_at _ _ _ _ _ _ hs).eqTrans (flags_exchange perm swap hs)
  ipra_rcases eq_or_ne (entry U s) zero as off | live with [sum,hr]
  · have z := Common.eqb_compl_zero_of_eq off
    exact (Common.eqb_compl_zero_of_eq (sum.eqTrans
      ((congrMul (.eqRefl _) z).eqTrans (mul_zero _)))).eqTrans z.eqSymm
  · have onBit := Common.eqb_compl_one_of_ne live
    have val := sum.eqTrans ((congrMul (.eqRefl _) onBit).eqTrans (Common.mul_one_right _))
    have pos := le_congr (.eqRefl _) val.eqSymm (le_trans hr (le_add_right _ _))
    exact (Common.eqb_compl_one_of_ne (OrderTactics.ne_zero_of_one_le pos)).eqTrans onBit.eqSymm

#print axioms exchanges_at
#print axioms exchange_at
#print axioms map_exchange
#print axioms opposite_exchange
#print axioms flags_exchange
#print axioms envelope_exchange

end LeanProofs.IPRA.Foundations.PermutationIncidence
