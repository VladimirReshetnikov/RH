import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeNameApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHalfPeriodZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeIdentification
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiChartDerivative

/-! The real half-period is a simple zero of the actual native damped
holomorphic chart. Its primitive-recursive derivative has a certified
reciprocal, ready to be transported through the sigma shift and gauge. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartZero

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_refl cross_symm cross_trans)
open GaussianNameReciprocal (apart product_one)
open GaussianNameRingLaws (zeroF oneF zero_fast multiply_zero_right)
open TerminalVacuumJacobiChartDerivative (chartDerivativeAt chart_differentiable_at)
open TerminalVacuumJacobiSigmaDerivativeNameApart (height derivative_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

abbrev chartF : PR 2 := TerminalVacuumJacobiGaugeValueName.nameF
abbrev derivativeF : PR 2 := TerminalVacuumJacobiDerivativeName.nameF
def chartData (d H : PTm n) := TerminalVacuumJacobiGaugeValueName.data two d H Z1 Z0
def derivativeData (d H : PTm n) := TerminalVacuumJacobiDerivativeName.data two d H one Z1 Z0

/-- The zero identification applies to the damped chart itself,
at independently sampled name precision. -/
theorem chart_zero (d H z : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent chartF zeroF (chartData d H) z := by
  let F := TerminalVacuumJacobiGaugeName.nameF
  let G := TerminalVacuumJacobiPointName.nameF
  let x := TerminalVacuumJacobiGaugeName.nameData two d H Z1 Z0
  let y := TerminalVacuumJacobiPointName.data two d Z1 Z0
  have hx := TerminalVacuumJacobiGaugeName.point_name two d H Z1 Z0 Common.one_le_two hd
  have hy := TerminalVacuumJacobiPointName.point_name two d Z1 Z0 Common.one_le_two hd
  have zero := TerminalVacuumJacobiHalfPeriodZero.point_zero d z hd
  have id := TerminalVacuumJacobiGaugeIdentification.named_equivalence two d H Z1 Z0 Common.one_le_two hd
  have step := multiply_equivalent F F G zeroF x x y z hx hx hy (zero_fast z)
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ hx)) (cross_to_diagonal _ _ _ _ zero)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ id)
    (cross_trans _ _ _ _ _ _ step (multiply_zero_right F x z z))

private theorem band (n : ℕ) (Γ : List (Fm PTm n)) : Γ ⊢[PRAAx] le (zabs (Z0 : ZT n)) (two*one) :=
  le_congr (zabs_ofNat zero).eqSymm (.eqRefl _) (zero_le _)

/-- The original half-period chart has value zero, the actual signed
complex derivative modulus and a positive derivative anchor. -/
theorem simple_zero (d H z : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] crossEquivalent chartF zeroF (chartData d H) z ⋏
      chartDerivativeAt two d H one Z1 Z0 ⋏ apart derivativeF (height d H) (derivativeData d H) := by
  have inside : Γ ⊢[PRAAx] lt (zabs (Z0 : ZT n)) H :=
    le_congr (congrSucc (zabs_ofNat zero)).eqSymm (.eqRefl _) hH
  have modulus := chart_differentiable_at two d H one Z1 Z0 Common.one_le_two hd inside (band n Γ)
  exact .andI (chart_zero d H z hd) (.andI modulus.andE₂.andE₂ (derivative_apart d H hd))

def inverseF : PR 2 := GaussianNameReciprocal.nameF derivativeF
def inverseData (d H : PTm n) := GaussianNameReciprocal.nameData (height d H) (derivativeData d H)

/-- Inverting the actual chart derivative gives the exact unit
product of native names at the original half-period. -/
theorem derivative_unit (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF derivativeF inverseF) oneF
      (multiplyData derivativeF inverseF (derivativeData d H) (inverseData d H)) (derivativeData d H) :=
  product_one derivativeF (height d H) (derivativeData d H)
    (TerminalVacuumJacobiDerivativeName.point_name two d H one Z1 Z0 Common.one_le_two hd (band n Γ))
    (derivative_apart d H hd)

#print axioms chart_zero
#print axioms simple_zero
#print axioms derivative_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartZero
