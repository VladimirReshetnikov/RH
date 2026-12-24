import IPRADerivations.Combinatorics.FiniteQuotients.TranslationLabelOrder

/-! # A transitive labeling uses at most one label per point

From any starting point, a translation reaching a given label
supplies a member of its fiber. Summing the positive fiber counts
bounds the number of labels by the size of the original interval. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedInverse (boundedInto bounded_into_at)
open FiniteLargestFiber (count subst_count class_counts_total)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (f : PTm 2)
variable {N R x y k j : PTm n}

theorem count_pos_of_reaches (hk : Γ ⊢[PRAAx] lt k N)
    (comp : Γ ⊢[PRAAx] compatible T f N x y)
    (reach : Γ ⊢[PRAAx] reaches T f N x y (inst2 f k y) j) :
    Γ ⊢[PRAAx] le one (count f N y j) := by
  unfold reaches at reach
  ipra_obtain ⟨ha,send⟩ := reach with [hk,comp] using
    [subst_compatible,subst_count,subst_sends,subst_inst2]
  have point := rowBound_at T (compatible_bound T f comp ha) hk
  have hit := sends_at T f send hk (.eqRefl _)
  exact le_trans (Common.one_le_succ _) (FiniteLargestFiber.ClassList.listed f _ _ _ _ point hit).andE₁

theorem le_of_transitive (hN : Γ ⊢[PRAAx] le one N) (hf : Γ ⊢[PRAAx] boundedInto f N R y)
    (comp : Γ ⊢[PRAAx] compatible T f N x y)
    (trans : Γ ⊢[PRAAx] transitive T f N R x y) :
    Γ ⊢[PRAAx] le R N := by
  have start := bounded_into_at f N R y zero hf hN
  refine le_congr (.eqRefl _) (class_counts_total f N R y hf) (le_sum_of_one_le _ ?_)
  ipra_enter [hj] with [hN,start,comp,trans] using
    [subst_pairT,subst_inst2,subst_compatible,subst_transitive]
  exact count_pos_of_reaches T f (k := zero) hN comp (transitive_at T f trans start hj)

/-- The same table order is divisible by each compatible transitive
label count, with no size assumption on the target interval. -/
theorem dvd_order (hN : Γ ⊢[PRAAx] le one N) (hf : Γ ⊢[PRAAx] boundedInto f N R y)
    (comp : Γ ⊢[PRAAx] compatible T f N x y) (trans : Γ ⊢[PRAAx] transitive T f N R x y) :
    Γ ⊢[PRAAx] dvd R (order T N x) :=
  dvd_order_of_le T f hN (le_of_transitive T f hN hf comp trans) hf comp trans

#print axioms dvd_order
#print axioms count_pos_of_reaches
#print axioms le_of_transitive

end LeanProofs.IPRA.Combinatorics.TranslationLabels
