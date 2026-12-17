import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitTheta
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaBasisPlaces

/-! # The orbit's selected matrix supplies both sets of supports

The orbit fixes the support dimension, the actual basis and the
readout at each prime. Append the basis to the address list and
replace the selected packets before testing the trace estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalGreedySubspaceSelection (greedyBasis translateBlockBody)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexStack (ThetaCosts)
open TerminalIndexStack.ThetaCosts (atExceptions)
open TerminalRateSelected (limit)
open TerminalTraceGram (Data)
open private selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)
variable (u : ThetaCosts 2) (b : PTm 2)

def selectedBasis :=
  let a := w.maps
  greedyBasis (translateBlockBody a.translations) a.G a.order a.target a.width
    (selectedParam w S t D) (w.scheduledSteps S t D)

def profile : Data 1 := { w.frame.trace with support := w.maps.target }

def withBasis : OrbitWitness :=
  let r := w.selectedRank S t D
  { w with frame := { w.frame with
    trace := w.profile.withBasis r (length w.frame.cut)
    cut := w.profile.basisCut w.frame.cut r (w.selectedBasis S t D) } }

def localBasis :=
  let e := (w.withBasis S t D).frame
  let r := w.selectedRank S t D
  let s := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  let q := TerminalIndexSplit.scalar (var 0 : PTm 2) (-s.rounded.val (var 0) (var 1))
  atExceptions e.trace e.cut r s e.power (w.scheduledSteps S t D) w.maps.width w.maps.width
    e.gamma e.volume
    (u.basisChoice w.profile w.frame.cut r (w.selectedBasis S t D) w.src.tests.target (var 0) q (var 1) b)

def basisChecks :=
  let a := w.withBasis S t D
  w.orbitData S t D ⋏ a.traceData S t D ⋏ w.localBasis S t D u b ⋏ a.rateGeometry S t D

theorem localTheta_of_basis
    (rank : Γ ⊢[PRAAx] le one (w.selectedRank S t D))
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (frame : Γ ⊢[PRAAx] (w.withBasis S t D).traceData S t D)
    (src : Γ ⊢[PRAAx] w.localBasis S t D u b) :
    Γ ⊢[PRAAx] (w.withBasis S t D).localTheta S t D u := by
  have hm : Γ ⊢[PRAAx] le one w.profile.degree := frame.andE₁.andE₁
  have shape := frame.andE₂.andE₂.andE₁
  have hh : Γ ⊢[PRAAx] le one w.profile.rows := shape.andE₁
  have hr : Γ ⊢[PRAAx] le (w.selectedRank S t D) w.profile.columns := shape.andE₂.andE₂.andE₂.andE₁
  have primes := orbit.andE₂.andE₂.andE₂.andE₂
  unfold localTheta ThetaCosts.alternatives atExceptions
  ipra_enter [hi,hp,bad] with [hm,hh,rank,hr]
  have target := (primes.allOpen.wk.wk.wk.impE hp).andE₂.andE₁
  have tests := ((src.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact u.choice_at_prime w.profile w.frame.cut (w.selectedRank S t D) (w.selectedBasis S t D)
    w.maps.measurement w.maps.rows hp hm hh rank hr target tests

theorem basis_checked
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (src : Γ ⊢[PRAAx] w.basisChecks S t D u b) :
    Γ ⊢[PRAAx] ((w.withBasis S t D).withTheta S t D u).checks S t D := by
  dsimp only [basisChecks] at src
  ipra_rcases src as ⟨orbit,frame,tests,pay⟩
  have rank := (w.rank_bounds S t D left sources large div bounds orbit).andE₁
  have places := w.localTheta_of_basis S t D u b rank orbit frame tests
  exact (w.withBasis S t D).theta_checked S t D u left sources large div bounds
    (.andI orbit (.andI frame (.andI places pay)))

#print axioms localTheta_of_basis
#print axioms basis_checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
