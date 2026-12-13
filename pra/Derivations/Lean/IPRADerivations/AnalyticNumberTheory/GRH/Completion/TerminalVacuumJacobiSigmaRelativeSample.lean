import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDyadicDecay
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhasePoint

/-! The actual reciprocal exponential observation of the relative
Gaussian argument pays the geometric derivative-tail radius. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRelativeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianFourierPhasePoint (point point_bound)
open GaussianPositiveRationalExponentialDecay (expF inverseData)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one_left)
open TerminalVacuumJacobiDyadicDecay (inverse_bound_at)
open TerminalVacuumJacobiOrigin (odd time timeDenominator)
open TerminalVacuumJacobiOriginSchedule (denominator_positive)
open TerminalVacuumJacobiSigmaDerivativeDecay (relative_exponent weighted_dyadic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relativeNumerator (c k : PTm n) := monus (time c (succ k)) (time c zero)

def observation (p c d k : PTm n) :=
  let A := relativeNumerator c k
  ap2 (GaussianNameReciprocal.nameF expF) p (inverseData A (timeDenominator d) A)

theorem weighted_sample (p c d k : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hscale : Γ ⊢[PRAAx] le (two*d) c) :
    Γ ⊢[PRAAx] bounded (qmul (point false (odd (succ k)) one) (observation p c d k))
      (num 3) (num 16*unit (num 3*k)) := by
  let R := num 4*succ k
  let X := time c zero
  let Y := R*timeDenominator d
  let Z := time c (succ k)
  have order : Γ ⊢[PRAAx] le Y (relativeNumerator c k) := by
    change Γ ⊢[PRAAx] le Y (monus Z X)
    have h : Γ ⊢[PRAAx] le (X+Y) Z := relative_exponent c d k hscale
    have split := eq_add_of_le (le_trans (le_add_right X Y) h)
    ipra_le sl h with -natEq split
  have hR := unit_positive (Γ := Γ) R
  have raw := inverse_bound_at R (relativeNumerator c k) (timeDenominator d) p (denominator_positive d hd) order
  have axis := point_bound (Γ := Γ) false (odd (succ k)) one (odd (succ k)) one (le_refl one) (le_refl one) (le_congr (mul_comm _ _) (.eqRefl _) (le_refl _))
  have scaled := bounded_product_one_left hR axis raw
  have hU : Γ ⊢[PRAAx] le one (num 16*unit (num 3*k)) := Common.one_le_mul (num 16) _ (by ipra_le!) (unit_positive (num 3*k))
  exact bounded_radius_mono _ _ _ _ _ hR hU
    (le_congr (by ipra_ring) (.eqRefl _) (weighted_dyadic k)) scaled

#print axioms weighted_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaRelativeSample
