import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalColumnRates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReciprocalSavings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJointLift

/-! # The reciprocal of the phase allowance

Charge the reciprocal short ratio and retain the logarithmic savings
from the grid, the level factors and all auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Products (fact)
open RationalLogarithmRate (inverse_columns paid under under_congr)
open TerminalRateJetCenter (precision)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def phaseSaving (r v e M : PTm 1) :=
  let E := levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)
  let F := fact (w.factors.price q).horizon
  ZT.ofNat (E*(w.levelSaving q r v e M + e*r*w.gridSaving q)) +
    ZT.ofNat (E*F*(e*monus v r))*(auxiliaryPrice q-ZT.ofNat one)

theorem price_scales (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let E := levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)
    Γ ⊢[PRAAx] le one E ⋏ le one (liftCoefficient q) := by
  let j := precision cutoffCoordinate
  have h := source_lift_scales q j (unit j) (num 192) guard (le_refl _) (le_refl _)
  exact .andI h.andE₁ (Common.one_le_mul _ _ h.andE₂.andE₁
    (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) h.andE₂.andE₂))

theorem inverse_allowance (u : GaussianWitness) (e : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let E := levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)
    let F := fact (w.factors.price q).horizon
    let r := u.phaseRank q
    let v := (u.phaseOrbit q).frame.trace.columns
    let M := (u.phaseOrbit q).M
    Γ ⊢[PRAAx] under (frameDen q r v e) (u.phaseDivisor q e * u.phaseAllowance q e) (E*F)
      (ZT.ofNat (e*r)*w.shortInversePrice q - w.phaseSaving q r v e M) := by
  intro E F r v M
  let z := TerminalGainCofinalSource.data q.movingInputs cutoffCoordinate
    (movingOrder q.tailOrder) zero zero
  have he := (price_scales q guard).andE₁
  have hf := factorial_positive (Γ := Γ) (w.factors.price q).horizon
  have cap := (RationalCyclicAction.integer_cap (Γ := Γ) (cosetAllowance q) z.placeCount).andE₂
  have den : Γ ⊢[PRAAx] shortCapDen q ≐ shortDen q :=
    (congrMul cap (.eqRefl _)).eqTrans (one_mul _)
  have saved := w.reciprocal_savings q r v e M hN guard
  have rate := inverse_columns (e*r) (e*monus v r) he hf saved.andE₁ saved.andE₂
    (w.short_inverse q hN guard) (paid one (-auxiliaryPrice q) (le_refl _))
  refine under_congr (Common.one_le_mul _ _ he hf)
    (congrMul (congrAp2 powF (.eqRefl _) den.eqSymm) (.eqRefl _)) (.eqRefl _) (.eqRefl _) ?_ rate
  dsimp only [phaseSaving,E,F]
  ipra_ring

#print axioms price_scales
#print axioms inverse_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
