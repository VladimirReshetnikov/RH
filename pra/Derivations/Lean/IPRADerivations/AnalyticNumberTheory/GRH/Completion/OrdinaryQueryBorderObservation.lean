import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingFirstBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBorderEdge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEdgeObservation

/-! # Lift observations at the translated and bordered row

The first block carries the product in projector order. This uses
only isometry of the two factors. Their reductions specifying the
chosen group elements are a separate condition. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 74000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (firstBlock first_block_point movingPoint)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)

def auxiliaryPoint (T : PTm 2) (x D t : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  movingPoint T (inst1 rankRequest.movingInputs.twist x) W (auxiliaryRank W) D t

def translatedEntry (T S : PTm 2) (b x i D B t s : PTm 1) :=
  let u := firstBlock T S (inst1 cutoffCoordinate x) D B t s
  borderEntry codeRows b x i (fstT u) (sndT u)

variable {M : PRAModel} {z : M.V} {T S : PTm 2} {b x i D B t s : PTm 1}

theorem dominatesAt.translated_entry (hi : dominatesAt M z x)
    (hr : lt i (rowCount b x) ∈ theory M z)
    (ht : auxiliaryPoint T x D t ∈ theory M z) (hs : auxiliaryPoint S x B s ∈ theory M z) :
    finalPoint .lift x (translatedEntry T S b x i D B t s) ∈ theory M z := by
  apply hi.border_entry hr
  unfold auxiliaryPoint at ht hs
  ipra_derive [ht,hs]
  exact first_block_point ((rank_twist_at x).weaken (List.nil_subset _)) ht hs

theorem dominatesAt.translated_observation (hi : dominatesAt M z x)
    (hr : lt i (rowCount b x) ∈ theory M z)
    (ht : auxiliaryPoint T x D t ∈ theory M z) (hs : auxiliaryPoint S x B s ∈ theory M z) :
    observationEntries M z .lift b x (translatedEntry T S b x i D B t s) :=
  hi.observation_entries .lift b (hi.translated_entry hr ht hs)

#print axioms dominatesAt.translated_entry
#print axioms dominatesAt.translated_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
