import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompressionTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAxisSums

/-! # Ordinary comparison via two sums on the ambient space

The query lists the source dimension first. Move it past the two
Bessel ranks before applying the single-axis trace identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianMatrixEnergy (ambientKernel subst_ambientKernel orbitArgs subst_orbitArgs compressions
  columnGram stableTranslations)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalProjectedEnergy.Regular (pointAction)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (axisSums subst_axisSums gaussianTraceTest subst_gaussianTraceTest
  gaussianTrace_of_axisSums axisSums_of_gaussianTrace)
open SpreadSplit.Bessel.Rows (keep)

section
variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f s a W : PTm n} {side reference : Bool}

private theorem compression_axis (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] axisSums side reference
      (ambientKernel W (Simultaneous.total q p (k+(two*r+one)) f) s) q p r k f s a) :
    Γ ⊢[PRAAx] gaussianTraceTest side reference (compressions (pointAction (Simultaneous.permutation true)))
      q p r k f s (orbitArgs q p (k+(two*r+one)) f W s) a := by
  ipra_rw [add_comm k (two*r+one)] at h using [subst_axisSums,subst_ambientKernel,Simultaneous.subst_total]
  ipra_rw [add_comm k (two*r+one)] using [subst_gaussianTraceTest,subst_orbitArgs]
  exact gaussianTrace_of_axisSums hq hp h

private theorem sum_axis (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] gaussianTraceTest side reference (compressions (pointAction (Simultaneous.permutation true)))
      q p r k f s (orbitArgs q p (k+(two*r+one)) f W s) a) :
    Γ ⊢[PRAAx] axisSums side reference
      (ambientKernel W (Simultaneous.total q p (k+(two*r+one)) f) s) q p r k f s a := by
  ipra_rw [add_comm k (two*r+one)] at h using [subst_gaussianTraceTest,subst_orbitArgs]
  ipra_rw [add_comm k (two*r+one)] using [subst_axisSums,subst_ambientKernel,Simultaneous.subst_total]
  exact axisSums_of_gaussianTrace hq hp h

end

variable (r : Request) (w : RegularWitness) (reference : Bool) (a W s : PTm 1)

def compressionSums :=
  let e := querySpan r w.projection.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  let K := ambientKernel W e.N s
  let tests := axisSums false reference K e.q e.p ρ k e.f s a ⋏
    axisSums true reference K e.q e.p ρ k e.f s a
  if reference then tests else le one (s*two) ⋏ tests

theorem traces_of_compression (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionSums r w reference a W s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      gaussianTraces r w reference a s compressionModel (compressionArgs r w W s) := by
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  cases reference
  · exact .andI h.andE₁ (.andI (compression_axis hq hp h.andE₂.andE₁)
      (compression_axis hq hp h.andE₂.andE₂))
  exact .andI (compression_axis hq hp h.andE₁) (compression_axis hq hp h.andE₂)

theorem compressionSums_of_traces (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      gaussianTraces r w reference a s compressionModel (compressionArgs r w W s)) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionSums r w reference a W s := by
  have fields := query_fields r w hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  cases reference
  · exact .andI h.andE₁ (.andI (sum_axis hq hp h.andE₂.andE₁)
      (sum_axis hq hp h.andE₂.andE₂))
  exact .andI (sum_axis hq hp h.andE₁) (sum_axis hq hp h.andE₂)

theorem compressionTests_of_sums (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (gram : [r.supplyGuard r.tailOrder] ⊢[PRAAx] columnGram W (querySpan r w.projection.span).N s)
    (stable : let e := querySpan r w.projection.span
      [r.supplyGuard r.tailOrder] ⊢[PRAAx] stableTranslations keep W s e.q e.p e.d e.f
        (sampleParameters e e.q) (sampleParameters e e.p))
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionSums r w reference a W s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionTests r w reference a W s :=
  .andI gram (.andI stable (traces_of_compression r w reference a W s hN h))

#print axioms traces_of_compression
#print axioms compressionSums_of_traces
#print axioms compressionTests_of_sums

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
