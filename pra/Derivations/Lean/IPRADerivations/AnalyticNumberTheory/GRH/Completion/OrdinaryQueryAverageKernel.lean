import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompressionTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageStable

/-! # Ordinary comparison through the rational unipotent averages

It suffices to choose orthonormal columns with the prescribed range.
The retained stability and both trace tests follow from the average
kernel, independently of the choice of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianMatrixEnergy (columnGram subst_columnGram stableTranslations subst_stableTranslations
  orbitArgs subst_orbitArgs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSingular (field subst_field)
open SpreadSplit.Bessel (averageRange stable_of_average trace_of_average gaussianTraceTest subst_gaussianTraceTest)
open SpreadSplit.Bessel.Rows (keep params)

private theorem average_rows {n : ℕ} {Γ : List (Fm PTm n)} {q p d f W s r k : PTm n}
    (a : PTm n) (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] d ≐ dimension r k)
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s)
    (h : Γ ⊢[PRAAx] averageRange W s q p r k f) :
    let z := orbitArgs q p d f W s
    Γ ⊢[PRAAx] stableTranslations keep W s q p d f (params q r k f) (params p r k f) ⋏
      gaussianTraceTest false true (compressionModel true) q p r k f s z a ⋏
      gaussianTraceTest true true (compressionModel false) q p r k f s z a := by
  dsimp only
  ipra_rw [hd] at hq using [subst_field]
  ipra_rw [hd] at hp using [subst_field]
  ipra_rw [hd] at gram using [subst_columnGram,Simultaneous.subst_total]
  ipra_rw [hd] using [subst_stableTranslations,subst_gaussianTraceTest,subst_orbitArgs]
  exact .andI (stable_of_average hq hp hk h)
    (.andI (trace_of_average false a hq hp gram h) (trace_of_average true a hq hp gram h))

variable (r : Request) (w : RegularWitness) (v : SeedPair) (a W s : PTm 1)

def averageTests :=
  let e := querySpan r w.projection.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  columnGram W e.N s ⋏ averageRange W s e.q e.p ρ k e.f

theorem compressionTests_of_average (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] averageTests r w W s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionTests r w true a W s := by
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have f := query_fields r w hN
  have rows := average_rows (r := ρ) (k := k) a f.andE₁ f.andE₂ (middle_positive r r.tailOrder)
    (add_comm k (two*ρ+one)) h.andE₁ h.andE₂
  exact .andI h.andE₁ rows

theorem tests_of_average (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] averageTests r w W s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianTests r w v true a W s
      compressionModel (compressionArgs r w W s) :=
  tests_of_compression r w v true a W s hN (compressionTests_of_average r w a W s hN h)

#print axioms compressionTests_of_average
#print axioms tests_of_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
