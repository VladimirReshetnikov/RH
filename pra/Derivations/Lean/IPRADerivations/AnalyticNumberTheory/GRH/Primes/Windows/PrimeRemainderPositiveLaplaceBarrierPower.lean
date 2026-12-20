import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceBarrierName
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerEnvelope
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.LogicTactics

/-! The actual barrier observations satisfy the defining rational
power equation with an explicit dyadic roundoff. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrierPower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.PowerDifference (gd)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_power)
open GaussianNaturalFraction (radius_rescale)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerEnvelope (adjacent_power geometric_bound)
open GaussianRationalReciprocal (power)
open PrimeRemainderPositiveLaplaceBarrier (barrier barrier_bounds)
open PrimeRemainderPositiveLaplaceBarrierName (sample same_denominator_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem selected_positive (a b j k D : PTm n) (ha : Γ ⊢[PRAAx] le b a)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (barrier a b j (succ k) D) := by
  let target := pw b j*pw (two*D) (succ k)
  have htarget : Γ ⊢[PRAAx] le one target := by ipra_metric_pos
  have accept := (barrier_bounds a b j (succ k) D ha).andE₂.andE₁
  ipra_rcases zero_or_succ (barrier a b j (succ k) D) as hr0 | hrs with [htarget, accept]
  · ipra_rw [hr0, pw_succ zero k, mul_zero, mul_zero] at accept
    exact le_lt_absurd _ (le_trans htarget accept) (le_refl one)
  · ipra_rw [hrs]
    ipra_metric_pos

/-- At the prescribed denominator the upper barrier overshoots its
exact power target by at most one adjacent power increment. -/
theorem integer_power_residual (a b j k D : PTm n)
    (ha : Γ ⊢[PRAAx] le b a) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) :
    let w := succ k
    let r := barrier a b j w D
    let P := pw a j*pw r w
    let T := pw b j*pw (two*D) w
    Γ ⊢[PRAAx] le T P ⋏ le (monus P T) (pw a j*(w*pw (two*D) k)) := by
  intro w r P T
  let old := pred r
  let H := pw a j
  let E := H*(w*pw (two*D) k)
  have order := barrier_bounds a b j w D ha
  have hr : Γ ⊢[PRAAx] r ≐ succ old := Common.pos_of_one_le (selected_positive a b j k D ha hb hD)
  have prev := le_congr (.eqRefl _) hr.eqSymm (le_refl (succ old))
  have before := order.andE₂.andE₂.allE old
  have below : Γ ⊢[PRAAx] lt old (barrier a b j w D) ⟶
      lt (pw a j*pw old w) (pw b j*pw (two*D) w) := by
    simpa only [Fm.subst_imp,subst_lt,PTm.subst_mul,pw,subst_ap2,
      PrimeRemainderPositiveLaplaceBarrier.subst_barrier,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      two,one,PTm.subst_succ,PTm.subst_zero] using before
  have strict : Γ ⊢[PRAAx] lt (H*pw old w) T := below.impE prev
  have prevLe : Γ ⊢[PRAAx] le old (two*D) := le_trans (le_of_lt prev) order.andE₁
  have g := geometric_bound (old+one) old (two*D) w
    (le_congr (hr.eqTrans (succ_eq_add_one old)) (.eqRefl _) order.andE₁) prevLe
  have inc : Γ ⊢[PRAAx] P ≐ H*pw old w+H*gd (old+one) old w := by
    dsimp only [P, H]
    ipra_rw [hr, succ_eq_add_one old, adjacent_power old w]
    ipra_ring
  have upper : Γ ⊢[PRAAx] le P (T+E) := by
    ipra_rw [pred_succ k] at g
    exact le_congr inc.eqSymm (.eqRefl _) (add_le_add₂ (le_of_lt strict) (mul_le_mul_left H g))
  exact .andI order.andE₂.andE₁ (Order.monus_le_of_le_add upper)

def target (a b j w : PTm n) : PTm n := radiusPoint (pw b j*pw two w) (pw a j)
def powerCost (k : PTm n) : PTm n := succ k*pw two k

/-- The defining power equation holds at every original barrier clock
with a uniform error cost independent of the base and its numerator. -/
theorem sample_power_against_target (a b j k p : PTm n) (ha : Γ ⊢[PRAAx] le b a)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (power (sample p a b j (succ k)) (succ k))
      (target a b j (succ k)) (powerCost k) (unit p) := by
  let w := succ k
  let D := unit p
  let r := barrier a b j w D
  let A := pw a j
  let B := pw b j
  let P := A*pw r w
  let T := B*pw (two*D) w
  let H := A*pw D w
  have hD := unit_positive (Γ := Γ) p
  have hDw := pw_one_le hD w
  have hA := pw_one_le (le_trans hb ha) j
  have hH : Γ ⊢[PRAAx] le one H := by ipra_metric_pos
  have raw := integer_power_residual a b j k D ha hb hD
  have pay : Γ ⊢[PRAAx] D*(A*(w*pw (two*D) k)) ≐ powerCost k*H := by
    unfold powerCost
    dsimp only [H, w]
    ipra_rw [pw_mul_bases two D k, pw_succ D k]
    ipra_ring
  have near := same_denominator_distance P T H (powerCost k) D hH hD raw.andE₁
    (le_congr (.eqRefl _) pay (mul_le_mul_left D raw.andE₂))
  have x : Γ ⊢[PRAAx] radiusPoint P H ≐ power (sample p a b j w) w :=
    (radius_congr (mul_comm _ _) (mul_comm _ _)).eqTrans
      ((radius_rescale (pw r w) (pw D w) A hDw hA).eqTrans (radius_power r D w hD).eqSymm)
  have y : Γ ⊢[PRAAx] radiusPoint T H ≐ target a b j w :=
    (radius_congr ((congrMul (.eqRefl _) (pw_mul_bases two D w)).eqTrans (mul_assoc _ _ _).eqSymm)
      (.eqRefl _)).eqTrans (radius_rescale (B*pw two w) A (pw D w) hA hDw)
  ipra_dist_congr near with [x, y]

def powerClock (k p : PTm n) : PTm n := GaussianFastValueCut.exponent (powerCost k) p

theorem scheduled_sample_power_against_target (a b j k p : PTm n) (ha : Γ ⊢[PRAAx] le b a)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (power (sample (powerClock k p) a b j (succ k)) (succ k))
      (target a b j (succ k)) one (unit p) := by
  ipra_radius_mono (sample_power_against_target a b j k (powerClock k p) ha hb)
  exact le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianFastValueCut.query_budget (powerCost k) p)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrierPower
