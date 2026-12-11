import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedCofinalFourier

/-! The existing common Gaussian clock pays the reciprocal-square
bound uniformly through the retained Fourier mode cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFourierModeClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone mesh_positive)
open GaussianEvenMomentWholeLine (count endpoints_cofinal query)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierCandidateErrorBudget (candidateClockCost)
open GaussianFourierFrequencyErrorBudget (frequencyClockCost)
open GaussianFourierGridRate (rounding)
open GaussianRationalHorner (positive_product)
open TwistThetaPeriodizedCofinalFourier (grid ratioCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem mode_clock_paid (t J c d x : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (two*d*(J*J)) (unit (grid t J c d x).clock) := by
  let g := grid t J c d x
  let u := g.residual+num 3
  let r := g.cutoff
  let T := g.height
  let E := g.spatialDenominator
  let N := g.spatialPanels
  let R := g.phaseRadius
  let F := g.frequencyPanels
  let q := g.clock
  let V := ratioCap J
  let H := num 12*(d*((E*N)*(E*N)))
  let z := rounding R*N+H+frequencyClockCost t R F T+candidateClockCost t (num 18*T) F
  have req : Γ ⊢[PRAAx] le (exponent (num 18*V) u) r :=
    le_trans (le_add_left _ (exponent (num 24) t)) (le_add_right _ _)
  have edge : Γ ⊢[PRAAx] le (num 18*V*unit u) E :=
    le_trans (query_budget _ _) (le_trans (dyadic_monotone _ _ req) (endpoints_cofinal r zero c d hd).andE₁)
  have base : Γ ⊢[PRAAx] le J (num 18*V*unit u) := by
    unfold V ratioCap
    ipra_le 143*𝔞 J+144*𝔞 J*sl (unit_positive (Γ := Γ) u)
  have hN : Γ ⊢[PRAAx] le one N :=
    positive_product g.refinement (count r zero c d) (le_add_right one _) (mesh_positive _ _ _)
  have inner : Γ ⊢[PRAAx] le J (E*N) :=
    le_trans (le_trans base edge) (le_congr (Common.mul_one_right E) (.eqRefl _) (mul_le_mul_left E hN))
  have cost : Γ ⊢[PRAAx] le (two*d*(J*J)) H := by
    unfold H
    ipra_le 2*𝔞 d*sl (Common.mul_le_mul inner inner)+10*𝔞 d*(𝔞 (E*N))^2
  have paid : Γ ⊢[PRAAx] le (z*unit (succ u)) (unit q) :=
    le_trans (query_budget _ _) (dyadic_monotone _ _ (le_add_left (exponent z (succ u)) (query r zero c d)))
  have jobs : Γ ⊢[PRAAx] le H z := le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have scale : Γ ⊢[PRAAx] le z (z*unit (succ u)) :=
    le_congr (Common.mul_one_right z) (.eqRefl _) (mul_le_mul_left z (unit_positive _))
  exact le_trans cost (le_trans jobs (le_trans scale paid))

#print axioms mode_clock_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFourierModeClock
