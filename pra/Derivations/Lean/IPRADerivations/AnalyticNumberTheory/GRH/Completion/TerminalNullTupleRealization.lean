import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTuplePadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSupported

/-! Construct the two tables needed for simultaneous coefficient extraction. Each site uses its own recorded family for both the selected pivot and every contributing word. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def valid (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω →
    (a.family s).valid ∈ Ω ∧ le (a.family s).rank a.m ∈ Ω ∧ le (horizon (a.family s).shape) a.N ∈ Ω

def weights (H u R : PTm 1) := tupleWeights a.p H u a.Q a.base a.records R

def pivots (H W : PTm 1) :=
  tuplePivots a.Q a.base a.records (lastResidue (pw a.p (succ H)) W a.words)

def address (H W : PTm 1) := bandIndex a.p a.J a.spacing (a.pivots H W) a.Q

def total (H W : PTm 1) := tupleSum a.p a.degree a.S H a.Q W (a.factors H) a.words

variable (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
include hp ok

theorem supported (H u R : PTm 1) :
    let W := a.weights H u R
    tupleSupported (theory M x) a.p a.degree a.S H a.m a.J a.spacing a.directions
      a.marks a.counts a.forward a.inverse a.edges a.N a.r a.Q (a.pivots H W) (a.factors H) a.base W := by
  intro W w hw live s hs
  let q := pw a.p (succ H)
  let v := lastResidue q W a.words
  have nil : Uses (theory M x) [] := by simp [Uses]
  obtain ⟨valid,hm,hN⟩ := ok s hs
  have nz : neg (rem (entry W w) q ≐ zero) ∈ theory M x := live
  have use := prepend hw (prepend nz (prepend hs nil))
  have last := last_residue q W a.words w (item use 0) (item use 1)
  have bounds := prepend hp (prepend hs (prepend hm (prepend hN nil)))
  have cap := close (maximal M x) bounds
    (a.site_capacity_bounds s (item bounds 0) (item bounds 1) (item bounds 2) (item bounds 3))
  refine ⟨a.family s,valid,hm,hN,cap.1,cap.2,?_,?_,?_,?_⟩
  · exact close (maximal M x) use (tuple_weights_digit a.p H u a.Q a.base a.records R w s
      (item use 0) (item use 1) (item use 2))
  · exact close (maximal M x) use (tuple_weights_digit a.p H u a.Q a.base a.records R v s
      last.andE₁ last.andE₂.andE₁ (item use 2))
  · exact close (maximal M x) use (tuple_pivots_at _ _ _ v s (item use 2))
  · exact close (maximal M x) use (tuple_rows_at a.p a.degree a.S H a.m a.J a.directions a.marks
      a.counts a.forward a.inverse a.edges a.N a.r a.Q a.base a.records w s (item use 0) (item use 2))

#print axioms supported

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
