import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimePairReplay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalLiftExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPairing

/-! # Paying for local pairings using two arrays of lifts

Both sides use the same prime classification. Each cell of the
transformed pairing can be its own sum, with independent readings on
the two sides. Entries beyond the selected block need a separate
integrality proof. No square change of basis on the lifted arrays is
required. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff mem_or_iff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalNormalForm (wellFormed)
open RationalPrimeMatrixReplay (pairedExpansion integral_transform_of_pairs)
open RationalDeterminantPrimeIntegral (integral)
open TerminalGainCofinalSource (LiftRoute activeData data)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)

variable {M : PRAModel} {x : M.V}

/-- A column of a lift at either place. Its length need not be the
dimension of the pairing. -/
def liftedValue (Ω : Set (Fm PTm 1)) (z : SourceData) (p r : PTm 1)
    (route : LiftRoute) (i y : PTm 1) : Prop :=
  (lt i r ∈ Ω → wellFormed y ∈ Ω ∧ route.expansion Ω z p y) ∧
  (le r i ∈ Ω → integral p y ∈ Ω)

theorem lifted_integral (gen : Generated M x) (s : Inputs) (u t B P p r : PTm 1)
    (route : LiftRoute) (cfg : activeData s u t B P p ∈ theory M x)
    (mode : route.applies (data s u t B P) p ∈ theory M x)
    (i y : PTm 1) (rows : liftedValue (theory M x) (data s u t B P) p r route i y) :
    integral p y ∈ theory M x := by
  have sides : (lt i r ⋎ le r i) ∈ theory M x := by
    ipra_derive []
    exact lt_or_le i r
  rcases mem_or_iff.mp sides with main | aux
  · obtain ⟨hy,series⟩ := rows.1 main
    exact route.expansion_integral gen s u t B P p y cfg hy mode series
  exact rows.2 aux

def liftPairs (Ω : Set (Fm PTm 1)) (z : SourceData) (p r D J V m : PTm 1)
    (route : LiftRoute) : Prop :=
  let mul := RationalMatrixProductDeterminant.product
  let side := liftedValue Ω z p r route
  pairedExpansion Ω p (mul (mul D J m) V m) m side side

theorem chart_pair_of_lifts (gen : Generated M x) (a : Chart) (s : Inputs)
    (u t B P p Q r D J V m : PTm 1) (route : LiftRoute)
    (cfg : activeData s u t B P p ∈ theory M x) :
    let z := data s u t B P
    let gain := ZT.ofNat r*stackThreshold z p
    route.applies z p ∈ theory M x →
    chartCost a p Q D J V m gain ∈ theory M x →
    liftPairs (theory M x) z p r D J V m route →
    chartPair a p Q D J V m gain ∈ theory M x := by
  intro z gain mode cost rows
  have hp := (mem_and_iff.mp (ipra_fact [cfg] =>
    TerminalGainCofinalSource.fixed_prime_cases s u t B P p cfg)).1
  have side (i : PTm 1) (_ : lt i m ∈ theory M x) :=
    lifted_integral gen s u t B P p r route cfg mode i
  exact ⟨cost,integral_transform_of_pairs gen p D J V m hp side side rows⟩

#print axioms lifted_integral
#print axioms chart_pair_of_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
