import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchActualPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarChosenGain

/-! Use one harmonic mesh for the signed gain and every archimedean
pricing estimate. The horizon floor explicitly sees the selected mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchSharedClock

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainScalarClockBounds (mesh horizon)

variable {Γ : List (Fm PTm 1)}

/-- Additional mesh required by archimedean pricing and any other consumer. -/
def meshAt (s : Inputs) (x t A : PTm 1) :=
  mesh (atNear s x t) (length (fixedPlaces s x t)) (totalPlaceCount x) (meshFloor s x t+A)

/-- The actual horizon floor pays the archimedean demand at the selected
mesh. An additional demand can be supplied before that scaling. -/
def horizonFloorAt (s : Inputs) (x t D A B : PTm 1) := meshAt s x t A*(horizonDemand s x t D+B)

def horizonAt (s : Inputs) (x t D A B : PTm 1) :=
  horizon (atNear s x t) (length (fixedPlaces s x t)) (totalPlaceCount x) (meshFloor s x t+A)
    (horizonFloorAt s x t D A B)

/-- The inputs to `TerminalGainScalarChosenGain.at_floors` are
`meshFloor s x t+A` and `horizonFloorAt s x t D A B`. These are the
exact same mesh and horizon as in the arithmetic price. -/
theorem paid (s : Inputs) (x t D A B : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let M := meshAt s x t A
    let L := horizonAt s x t D A B
    Γ ⊢[PRAAx] le (meshFloor s x t) M ⋏ le (M*horizonDemand s x t D) L ⋏
      le A M ⋏ le (M*B) L := by
  intro M L
  let F := meshFloor s x t
  let H := horizonDemand s x t D
  let K := horizonFloorAt s x t D A B
  have clock := TerminalGainScalarCofinalClock.scheduled s x t (F+A) K srcF srcG large
  have hM : Γ ⊢[PRAAx] le (F+A) M := clock.andE₁
  have hL : Γ ⊢[PRAAx] le (M*(H+B)) L := clock.andE₂.andE₁
  exact .andI (le_trans (le_add_right _ _) hM)
    (.andI (le_trans (mul_le_mul_left M (le_add_right _ _)) hL)
      (.andI (le_trans (le_add_left _ _) hM) (le_trans (mul_le_mul_left M (le_add_left _ _)) hL)))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchSharedClock
