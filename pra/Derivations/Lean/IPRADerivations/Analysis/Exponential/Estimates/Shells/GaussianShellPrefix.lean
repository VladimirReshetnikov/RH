import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedFiniteSumFamily

/-! # Precision for the common prefix of two shell sums -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellSeries

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (exponent query_budget)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianNamedFiniteSumFamily (finite finite_distance)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cut (R p : PTm n) := succ (succ (R+p))
def tick (R p : PTm n) := exponent (cut R p) (cut R p)

ipra_subst cut
ipra_subst tick

theorem cut_le (R p q : PTm n) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] le (cut R p) (cut R q) :=
  Common.succ_le_succ (Common.succ_le_succ (add_le_add_left R hpq))

theorem cut_tick (R p : PTm n) : Γ ⊢[PRAAx] le (cut R p) (tick R p) :=
  le_add_right _ _

/-- Both row clocks pay for the earlier prefix with two bits to spare. -/
private theorem tick_budget (R p q : PTm n) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] le (cut R p * unit (succ (succ p))) (unit (tick R q)) := by
  have hN := cut_le R p q hpq
  have hU := GaussianFactorBudget.power_monotone_length two (succ (succ p)) (cut R q)
    (le_succ_self one) (le_trans (Common.succ_le_succ (Common.succ_le_succ (le_add_left p R))) hN)
  exact le_trans (mul_le_mul_right _ hN)
    (le_trans (mul_le_mul_left _ hU) (query_budget (cut R q) (cut R q)))

/-- Changing all retained row observations costs half of the earlier tolerance. -/
theorem prefix_distance (f : PR 2) (t : PTm 2) (R p q x : PTm n)
    (hpq : Γ ⊢[PRAAx] le p q) (hreg : Γ ⊢[PRAAx] regularRows f t (cut R p) x) :
    Γ ⊢[PRAAx] distanceBounded (finite f t (tick R q) (cut R p) x)
      (finite f t (tick R p) (cut R p) x) one (unit (succ p)) := by
  have a := tick_budget (Γ := Γ) R p p (le_refl p)
  have b := tick_budget R p q hpq
  have e := finite_distance f t (tick R q) (tick R p) (cut R p) x hreg
  have half := distance_radius_mono _ _ _ _ two (unit (succ (succ p)))
    (positive_product _ _ (unit_positive (tick R q)) (unit_positive (tick R p)))
    (unit_positive _) (le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_right (unit (tick R q)) a)
        (mul_le_mul_right (unit (tick R p)) b))) e
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
    (le_congr ((pw_succ two (succ p)).eqTrans (mul_comm _ _)) (one_mul _).eqSymm
      (le_refl (unit (succ (succ p))))) half

#print axioms cut_le
#print axioms cut_tick
#print axioms prefix_distance

end LeanProofs.IPRA.Analysis.GaussianShellSeries
