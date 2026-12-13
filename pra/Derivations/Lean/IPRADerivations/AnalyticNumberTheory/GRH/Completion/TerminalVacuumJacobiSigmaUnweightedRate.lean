import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUnweightedRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightTransfer

/-! The actual unweighted sigma quotient converges to one at
the origin. Choose the smaller of the two allowable neighborhoods
before choosing a denominator or signed step. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUnweightedRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyModulus multiply_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (subst_binaryLength)
open TerminalVacuumJacobiSigmaChartIdentity (ratioF ratio stepF stepData)
open TerminalVacuumJacobiSigmaChartRate (normalized_ratio)
open TerminalVacuumJacobiSigmaNormalize (weightF weight sigmaF sigma)
open TerminalVacuumJacobiSigmaUnweightedRatio (quotientF quotient quotient_name weighted_quotient)
open TerminalVacuumJacobiSigmaWeightRate (weight_close)
open TerminalVacuumJacobiSigmaWeightTransfer (working transfer)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "chartRadius" => TerminalVacuumJacobiSigmaChartRate.radius
local notation "weightRadius" => TerminalVacuumJacobiSigmaWeightRate.radius
local notation "chartClock" => TerminalVacuumJacobiSigmaChartRate.clock

def radius (d H t : PTm n) := chartRadius d H (working t)+weightRadius d H (working t)
def clock (m d H t : PTm n) (u v : ZT n) :=
  working t + weightRadius d H (working t) + chartClock m d H (working t) u v

ipra_subst working [GaussianCoefficientNameBounds.subst_unit]
ipra_subst radius [TerminalVacuumJacobiSigmaChartModulus.subst_radius,TerminalVacuumJacobiSigmaWeightRate.subst_radius]
ipra_subst clock [TerminalVacuumJacobiSigmaChartModulus.subst_clock,TerminalVacuumJacobiSigmaWeightRate.subst_radius]

theorem unweighted_ratio (m d H t j : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (radius d H t)*size u v) m)
    (late : Γ ⊢[PRAAx] le (clock m d H t u v) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 quotientF j (quotient m d H u v)) qone one (unit t) := by
  let p := working t
  let x := weight m d H u v
  let y := quotient m d H u v
  let k := exponent (multiplyModulus weightF quotientF x y) j
  have hc : Γ ⊢[PRAAx] le (p + weightRadius d H p) j := le_trans (le_add_right _ _) late
  have hw := weight_close m d H p k u v hm hd
    (le_trans (mul_le_mul_right _ (unit_monotone (le_add_left _ _))) small)
    (le_trans (le_trans (le_add_left _ _) hc) (le_add_right _ _))
  have hr := normalized_ratio m d H p j u v hm hd hH step
    (le_trans (mul_le_mul_right _ (unit_monotone (le_add_right _ _))) small)
    (le_trans (le_add_left _ _) late)
  exact transfer weightF quotientF ratioF x y (ratio m d H u v) t j
    (quotient_name _ _ _ _ _ hm hd step) (weighted_quotient _ _ _ _ _ hm hd step)
    (le_trans (le_add_right _ _) hc) hr
    (multiply_canonical stepF sigmaF (stepData m d u v) (sigma m d H u v) k) hw

#print axioms unweighted_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUnweightedRate
