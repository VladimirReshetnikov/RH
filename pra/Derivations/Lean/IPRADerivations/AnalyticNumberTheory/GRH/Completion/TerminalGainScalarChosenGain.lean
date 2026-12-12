import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarCofinalBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarCofinalClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarSigned

/-! The signed lower bound at the computed cofinal gain mesh, with
its positive scale and the budget for changing the original clock. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarChosenGain

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open TerminalGainCofinalSource (data ready)
open TerminalGainScalarClockBounds (mesh horizon)
open TerminalGainScalarMeshBudget (rate)
open TerminalGainScalarSigned (denominator gain)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne allUnits)

variable {Γ : List (Fm PTm 1)}

theorem at_floors (s : Inputs) (x t B P M₀ L₀ : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (guards : Γ ⊢[PRAAx] ready (data s x t B P) (totalPlaceCount x)) :
    let z := data s x t B P
    let config := atNear s x t
    let u := length z.places
    let c := totalPlaceCount x
    let M := mesh config u c M₀
    let L := horizon config u c M₀ L₀
    let V := rate z.far
    let J := denominator s x t B P V
    let w := column M L
    let v := classOne z w z.far (var 0)+z.rank*allUnits z w z.far (var 0)
    Γ ⊢[PRAAx] le M₀ M ⋏ le L₀ L ⋏ le one J ⋏
      zle (gain s x t B P M L V) (ZT.ofNat J*ZT.ofNat v) ⋏
      le (num 3*(z.lifts*pw z.baseLogDen (num 4))*TerminalGainScalarMesh.errorBound config u c x L)
        (V*fact L*TerminalGainScalarAmounts.errorUnit config u c x z.baseLogNum) := by
  intro z config u c M L V J w v
  have clocks := TerminalGainScalarCofinalClock.scheduled s x t M₀ L₀ srcF srcG large
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos using [V,rate]
  have q : Γ ⊢[PRAAx] le one (phi z.modulus) := totient_positive s.leftModulus srcF.andE₁
  have xPositive := guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have far := le_trans xPositive guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hJ : Γ ⊢[PRAAx] le one J := by
    have F := LeanProofs.IPRA.Analysis.GammaEulerMesh.factorial_positive (Γ := Γ) (harmonicHorizon config)
    have X := LeanProofs.IPRA.Analysis.GammaEulerMesh.factorial_positive (Γ := Γ) x
    ipra_pos [hV,F,q,far,X] using [J,denominator]
  have lower := TerminalGainScalarSigned.lower s x t B P M L V right guards clocks.andE₂.andE₂
  have paid := TerminalGainScalarCofinalBudget.paid s x t B P L right srcF srcG large hB
  exact .andI clocks.andE₁ (.andI clocks.andE₂.andE₁ (.andI hJ (.andI lower paid)))

#print axioms at_floors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarChosenGain
