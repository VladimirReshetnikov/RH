import IPRADerivations.Combinatorics.WeightedTests.SpreadImageSearch
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentWindow
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkLabels

/-! # Use the image of a list as the exceptional part of a stabilizer

The payload following the place and field data describes the list.
An index recovered by bounded search labels each selected element,
even if some entries occur more than once. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Listing

open_ipra
open Slots (atPlace window fixer bit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkLabels (labels subst_stores)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def marked (L : PTm 2) : PTm 2 :=
  hit L (var 0) (sndT (sndT (sndT (sndT (sndT (var 1))))))

theorem marked_at (L : PTm 2) (s j M z q ρ t : PTm n) :
    Γ ⊢[PRAAx] inst2 (marked L) s (atPlace j M z (window q ρ t)) ≐ hit L s t := by
  ipra_eval [marked,hit,atPlace,window,subst_eqb,subst_inst2]

theorem labels_of_list (L V : PTm 2) (v j M z q ρ w : PTm n) {N G : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] labels (save L) (load L) (fixer V) (marked L) N G v
      (atPlace j M z (window q ρ (data N G w))) (data N G w) := by
  unfold labels
  refine .andI ?_ ?_
  · ipra_enter [_hs] with [hN] using [Slots.subst_atPlace,Slots.subst_window,subst_data,subst_stores]
    refine .andI (save_lt L _ _ _ hN) ?_
    ipra_rw [marked_at]
    ipra_rcases bit V (var 0) (Syn.shift v) as off | on
    · ipra_rw [off,mul_zero]
      exact zero_le _
    · ipra_rw [on]
      exact le_congr (by ipra_ring) (.eqRefl _) (le_refl _)
  · ipra_enter [_hi] with [hG] using [subst_data,subst_inst2]
    exact load_lt L _ _ _ hG

#print axioms marked_at
#print axioms labels_of_list

end LeanProofs.IPRA.Combinatorics.WeightedTests.Listing
