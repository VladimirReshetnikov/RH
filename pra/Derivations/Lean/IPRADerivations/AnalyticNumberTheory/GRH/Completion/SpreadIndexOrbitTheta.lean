import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaPlaces

/-! # The local readings of the actually selected orbit

The coefficient weights determine the mixed data. The rank bound
comes from the orbit, before the local comparisons. The same
rank and measured matrix enter the exceptional tests. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (ThetaCosts)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1) (u : ThetaCosts 2)

def withTheta : OrbitWitness :=
  { w with frame := { w.frame with
      change := u.change w.frame.trace w.frame.cut (w.selectedRank S t D) } }

def localTheta :=
  let e := w.frame
  let b := w.maps
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  u.alternatives e.trace e.cut (w.selectedRank S t D) o e.power (w.scheduledSteps S t D)
    b.width b.width e.gamma e.volume (w.selectedW S t D) b.rows

def thetaChecks :=
  w.orbitData S t D ⋏ w.traceData S t D ⋏ w.localTheta S t D u ⋏ w.rateGeometry S t D

theorem theta_checked
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (src : Γ ⊢[PRAAx] w.thetaChecks S t D u) :
    Γ ⊢[PRAAx] (w.withTheta S t D u).checks S t D := by
  unfold thetaChecks at src
  ipra_rcases src as ⟨orbit,frame,localData,pay⟩
  have rank := (w.rank_bounds S t D left sources large div bounds orbit).andE₁
  have places := u.readings_of_alternatives w.frame.trace w.frame.cut (w.selectedRank S t D)
    _ _ _ _ _ _ _ _ _ frame.andE₁ frame.andE₂.andE₂.andE₁ rank localData
  exact .andI orbit.andE₁ (.andI orbit.andE₂.andE₁
    (.andI orbit.andE₂.andE₂ (.andI frame (.andI places pay))))

#print axioms theta_checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
