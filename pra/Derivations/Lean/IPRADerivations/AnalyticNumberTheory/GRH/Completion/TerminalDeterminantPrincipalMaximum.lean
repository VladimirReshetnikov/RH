import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantMaximum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPriceBound
import IPRADerivations.Core.OrderTactics

/-! # Use the exact price of the proposed row to select its largest admissible height -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalAmountReserve (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (loss)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)
open GammaEulerMesh (factorial_positive)
open TerminalRateCeiling (under)
open TerminalRateClearing (exact_scale)
open TerminalLiftKernel.Program (spend)

variable {Γ : List (Fm PTm 1)}
variable (s : Inputs) (t B I A h r : PTm 1) (R : ZB) (extra v : PTm 1)

/-- Both the logarithm and the period are sampled on the row's own mesh. -/
def principalMaximum :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let fee := principalPrice s t B I A h r R extra
  let M := fee.mesh
  let L := fee.horizon
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  archMaximum E (fact L) (denominator s x t B) z.lifts (totalPlaceCount x)
    H (x*z.base) (logNum M (fact L) p) (clearing z A) r v (level s x t B)
    (loss s x t B) (principalResidual s t B I A h r R extra)

theorem principal_net_iff_maximum (arch : ZT 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (rep : Γ ⊢[PRAAx] le one (clearing
      (data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)) A*h*r)) :
    Γ ⊢[PRAAx] Fm.iff (principalNet s t B I A h r R extra v arch)
      (zle arch (principalMaximum s t B I A h r R extra v)) := by
  have hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate) :=
    CenteredGeometricPrimeModelGuard.totient_positive _
      (SpreadWeightLogNear.far_cutoff_guards s _ t sources.andE₁ sources.andE₂ large).andE₂.andE₁
  have hp := OrderTactics.one_le_of_mul_left (OrderTactics.one_le_of_mul_left rep)
  exact original_net_iff_maximum _ _ _ _ _ _ _ _ _ _ _ _ _ arch _
    (Common.one_le_two_mul _ hf) hp (factorial_positive _)

theorem net_at_maximum
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (rep : Γ ⊢[PRAAx] le one (clearing
      (data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)) A*h*r)) :
    Γ ⊢[PRAAx] principalNet s t B I A h r R extra v
      (principalMaximum s t B I A h r R extra v) :=
  (principal_net_iff_maximum s t B I A h r R extra v _ sources large rep).iffMpr
    (PolynomialBisection.zle_refl _)

theorem height_at_maximum (U V : PTm 1) (arch : ZT 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (rep : Γ ⊢[PRAAx] le one (clearing
      (data s cutoffCoordinate t B (TerminalGainArchCofinal.level s cutoffCoordinate t I)) A*h*r))
    (hB : Γ ⊢[PRAAx] le one B)
    (rate : Γ ⊢[PRAAx] under U V (denominator s cutoffCoordinate t B) (ZT.ofNat h*arch))
    (net : Γ ⊢[PRAAx] principalNet s t B I A h r R extra v arch) :
    Γ ⊢[PRAAx] under U V (denominator s cutoffCoordinate t B)
      (ZT.ofNat h*principalMaximum s t B I A h r R extra v) := by
  have hd := (exact_scale s _ t B sources.andE₁ sources.andE₂ large hB).andE₁
  have le := (principal_net_iff_maximum s t B I A h r R extra v arch sources large rep).iffMp net
  exact spend hd rate (PolynomialBisection.zle_scale h le)

#print axioms principal_net_iff_maximum
#print axioms net_at_maximum
#print axioms height_at_maximum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
