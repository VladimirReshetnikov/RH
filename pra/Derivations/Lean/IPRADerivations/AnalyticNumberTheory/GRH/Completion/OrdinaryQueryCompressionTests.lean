import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianStableTranslations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompressionMeasurements
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAmbientPrices

/-! # Gaussian comparison tests for a stable compression

Both axes use the same compressed action. Only the trace is
prescribed on a single factor, permitting arbitrary choices of
orthonormal coordinates on the source. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (columnGram stableTranslations orthonormal_of_gram isometries_of_stable)
open OrdinaryInvolutionQueryRule (Request)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep)

variable (r : Request) (w : RegularWitness) (v : SeedPair) (reference : Bool) (a W s : PTm 1)

def compressionTests :=
  let e := querySpan r w.projection.span
  columnGram W e.N s ⋏
    stableTranslations keep W s e.q e.p e.d e.f (sampleParameters e e.q) (sampleParameters e e.p) ⋏
    gaussianTraces r w reference a s compressionModel (compressionArgs r w W s)

theorem tests_of_compression (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionTests r w reference a W s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianTests r w v reference a W s
      compressionModel (compressionArgs r w W s) := by
  dsimp only [compressionTests] at h
  ipra_rcases h as ⟨gram,stable,traces⟩
  have f := query_fields r w hN
  have iso := isometries_of_stable f.andE₁.andE₁ f.andE₂.andE₁ gram stable
  have measure := measurements_of_compression r w v W s
  exact .andI traces (.andI (measure true hN iso) (.andI (measure false hN iso)
    (gram_of_compression r w v W s hN (orthonormal_of_gram gram))))

#print axioms tests_of_compression

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
