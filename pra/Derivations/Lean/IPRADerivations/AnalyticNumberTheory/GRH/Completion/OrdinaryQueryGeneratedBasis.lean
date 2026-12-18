import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSourceIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGeneratedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetBasis

/-! # Install an exact basis in the ordinary Gaussian witness

A unit projection scale preserves the canonical source code when the
regular span is generated. This applies to the explicit rational basis
on the chosen prefix of Bessel cosets. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalGaussianEmbedding (scalarOne)
open RationalProjectedEnergy.Regular (Span)
open RationalRowSpanGaussianEmbedding (matrix)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadSplit.Bessel (cosetBasis cosetWidth)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (r : Request)

def withBasis (W s : PTm 1) : GaussianWitness :=
  { u with data := { u.data with projection := { u.data.projection with scale := scalarOne } }
           reference := true
           W := W
           s := s }

theorem generated_basis (V s : PTm 1) :
    let e := querySpan r u.data.projection.span
    let W := matrix V e.N s
    Γ ⊢[PRAAx] ((u.withBasis W s).generated r).W ≐ W :=
  Span.normalized_one_real V (querySpan r u.data.projection.span).N s

def fromCosets (C : PTm 1) : GaussianWitness :=
  let e := querySpan r u.data.projection.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  u.withBasis (cosetBasis e.q e.p ρ k e.f C) (cosetWidth e.q e.p ρ k e.f C)

theorem generated_coset (C : PTm 1) :
    let e := querySpan r u.data.projection.span
    let ρ := rank (nearRank cutoffCoordinate)
    let k := sourceRank cutoffCoordinate
    Γ ⊢[PRAAx] ((u.fromCosets r C).generated r).W ≐ cosetBasis e.q e.p ρ k e.f C := by
  intro e ρ k
  let W := cosetBasis e.q e.p ρ k e.f C
  let s := cosetWidth e.q e.p ρ k e.f C
  change Γ ⊢[PRAAx] Span.normalizedSource scalarOne W (Simultaneous.total e.q e.p e.d e.f) s ≐ W
  have hd : Γ ⊢[PRAAx] e.d ≐ dimension ρ k := add_comm k (two*ρ+one)
  ipra_rw [hd] using [Span.subst_normalizedSource,Simultaneous.subst_total]
  exact Span.normalized_one_real _ _ _

#print axioms generated_basis
#print axioms generated_coset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.GaussianMatrixEnergy (subst_columnGram)
open OrdinaryInvolutionQueryRule (Request)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (subst_selectedRange)

theorem selectedAverageTests_congr_basis {Γ : List (Fm PTm 1)} {r : Request} {v : RegularWitness}
    {w : PTm 2} {t W W' s : PTm 1} (h : Γ ⊢[PRAAx] W ≐ W')
    (tests : Γ ⊢[PRAAx] selectedAverageTests r v w t W' s) :
    Γ ⊢[PRAAx] selectedAverageTests r v w t W s := by
  dsimp only [selectedAverageTests] at tests ⊢
  refine .andI ?_ (.andI ?_ tests.andE₂.andE₂)
  · ipra_rw [h] using [subst_columnGram]
    exact tests.andE₁
  ipra_rw [h] using [subst_selectedRange]
  exact tests.andE₂.andE₁

#print axioms selectedAverageTests_congr_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
