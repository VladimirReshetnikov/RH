import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

/-! # Rank bounds before the local coefficient tests

The selected rank and the measured matrix use exactly the orbit and
step count of the scalar comparison. The orbit estimates already force
a nonempty selection before the trace or local coefficient tests. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalCyclicAction (retained)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RationalMatrixAlgebra (matMul matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open RootFreeGreedyRank (greedyStepCount199)
open SpreadColumnBasis (scalarMoves sumWidth sumMetric boxesByColour sourceBase source_room)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (baseLogNum baseLogDen)
open TerminalRateSelected (limit)
open TerminalSourceFamilyTable (familyAt tableSize)
open private natCode_nonneg_rat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

theorem orbitData_of_checks (h : Γ ⊢[PRAAx] w.checks S t D) :
    Γ ⊢[PRAAx] w.orbitData S t D :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ h.andE₂.andE₂.andE₁)

theorem rank_bounds
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (h : Γ ⊢[PRAAx] w.orbitData S t D) :
    Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏ le (w.selectedRank S t D) w.frame.trace.columns := by
  let b := w.maps
  let n := cutoffCoordinate
  dsimp only [orbitData,basicData,sourceShape,matrixData] at h
  ipra_rcases h as ⟨basic,shape,maps⟩
  ipra_rcases basic as ⟨hM,_,sym,piv,hN,width⟩
  ipra_rcases shape as ⟨cell,occupied,hk,hh,dim,rows,boxes⟩
  ipra_rcases maps as ⟨form,orbit,tests⟩
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hsel := selected_parameters S n t w.M D b.width sources.andE₁ sources.andE₂ large orig div hM bounds
  ipra_rcases hsel as ⟨_,period,hf,fit,_⟩
  have room := source_room cell occupied hk hf hh rows boxes
  have sel := selection_of_orbit S n t w.M b.translations b.product b.inverse b.first b.second b.orbit
    b.G b.H b.E b.F b.Z b.scale b.order b.target b.width w.frame.trace.columns b.actionCode
    b.groupCode b.measurement b.rows two (natCode one) sources places hM width fit period sym piv hN
    orbit dim room form tests PhiLower.prime_two (natCode_nonneg_rat one)
  have rank := sel.andE₂.andE₂
  exact .andI rank.andE₁ rank.andE₂.andE₁

#print axioms rank_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
