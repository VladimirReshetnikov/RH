import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselDiagonalTest

/-! # A single trace formula suffices at each ordinary prime

The character test uses the source block first, the energy
estimate uses the chain first. Change only the dimension in
the enumeration, keeping the model and its argument fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (factor factorModulus total args subst_args subst_total)
open GaussianRationalSyntheticBounds (subst_natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalArgmin (subst_rationalLE)
open RationalMatrixFamilies (subst_arguments)
open RationalProjectedEnergy (ProjectionData)
open RationalSignedPairing (subst_correlations)
open SpreadBesselScale (sourceRank)
open SpreadClassPairing (character)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSingular (tracesOn)
open SpreadSplit
open SpreadSplit.Bessel hiding rank

variable (r : Request) (w : RegularWitness) (D : ProjectionData 1)
  (side reference : Bool) (a : PTm 1)

def localTrace :=
  let e := querySpan r w.projection.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  let m := factorModulus side e.q e.p
  let s := w.projection.width
  if reference then
    tracesOn side D.model (scaledReal normalizedPhase) e.q e.p (dimension ρ k) e.f s
      D.modelArg (realData s (Dilation.key m ρ k e.f zero))
  else
    le one s ⋏ tracesOn side D.model (scaledReal (character (action zero))) e.q e.p
      (dimension ρ k) e.f s D.modelArg (realData s (pairT s (datum m ρ k e.f s a zero)))

theorem local_character (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (read : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localTrace r w D side reference a) :
    let e := querySpan r w.projection.span
    let s := w.projection.width
    [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      (D.onFiber (factor (!side)) e.args zero s).characterTest s e.N e.args := by
  intro e s
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have eq : [r.supplyGuard r.tailOrder] ⊢[PRAAx] e.d ≐ dimension ρ k := add_comm _ _
  ipra_rcases bessel_fields r w side hN as ⟨hq,hp,hf⟩
  change _ ⊢[PRAAx] (D.onFiber (factor (!side)) (args e.q e.p e.d e.f) zero s).characterTest
    s (total e.q e.p e.d e.f) (args e.q e.p e.d e.f)
  dsimp only [ProjectionData.characterTest,ProjectionData.onFiber]
  ipra_rw [eq] using [subst_total,subst_args,subst_correlations,subst_arguments,subst_rationalLE,
    subst_natCode]
  cases reference
  · dsimp only [localTrace,Bool.false_eq_true,if_false] at read
    exact sampled_character_test (U := zero) D a zero hq hp read.andE₁ hf read.andE₂
  · exact reference_character_test D zero hq hp hf read

#print axioms local_character

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
