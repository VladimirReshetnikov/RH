import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFrameLengths

/-! # Real bounds on the ordinary frame from squared column lengths

For the frame of the ordinary table W put S = WᵀV, with V the
ambient inclusion of the marked space. The frame metric and its
restriction to independent short columns are automatically positive.
A larger pool of short columns can be used by selecting a prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open OrdinaryInvolutionQueryRule (Request)
open RationalDivision (divide)
open RationalFrameRestriction (analysis_full)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (embed)
open RationalGramBound (ratio)
open RationalIndependentColumns (columnCap selectedRank selectedBlock)
open RationalMatrixAlgebra (identityMat matMul)
open RationalMeasuredLattice (completion_of_lengths completion_from_pool)
open RationalPrimeValuation (nonzero)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w : RegularWitness) (r v e X y : PTm 1)

def frameColumns :=
  let a := markedProjection q w
  matMul (frameResponse q w) (ambientInclusion q w) a.span.cols a.span.rows a.columns

theorem frame_columns_full (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let a := markedProjection q w
    Γ ⊢[PRAAx] fullColumns (frameColumns q w) a.span.cols a.columns := by
  have h := response_action q w (frameResponse q w) guard (frame_response q w guard)
  exact analysis_full h.andE₁ h.andE₂.andE₁

def frameLengths (t : PTm 1) :=
  let b := (markedProjection q w).span.cols
  let S := frameColumns q w
  columnCap (identityMat b) (matMul S X b (e*v) t) b t (ratio (shortCapNum q) (shortCapDen q)) ⋏
    columnCap (identityMat b) S b (e*v) (ratio (auxiliaryNum q) (auxiliaryDen q)) ⋏
    nonzero y ⋏ bounded (embed (divide y (chosenLift q v e))) one one

theorem short_basis_of_frame_lengths
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (dim : Γ ⊢[PRAAx] (markedProjection q w).columns ≐ e*v)
    (hx : Γ ⊢[PRAAx] fullColumns X (e*v) (e*r))
    (caps : Γ ⊢[PRAAx] frameLengths q w v e X y (e*r)) :
    Γ ⊢[PRAAx] shortBasisBounds q r v e (frameMetric q w) X y :=
  .andI (completion_of_lengths (frame_columns_full q w guard) dim hx caps.andE₁ caps.andE₂.andE₁)
    caps.andE₂.andE₂

theorem short_basis_of_frame_pool (t : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (dim : Γ ⊢[PRAAx] (markedProjection q w).columns ≐ e*v)
    (enough : Γ ⊢[PRAAx] le (e*r) (selectedRank (frameMetric q w) X (e*v) t))
    (caps : Γ ⊢[PRAAx] frameLengths q w v e X y t) :
    let G := frameMetric q w
    Γ ⊢[PRAAx] shortBasisBounds q r v e G (selectedBlock G X (e*v) t (e*r)) y :=
  .andI (completion_from_pool (frame_columns_full q w guard) dim enough caps.andE₁ caps.andE₂.andE₁)
    caps.andE₂.andE₂

#print axioms frame_columns_full
#print axioms short_basis_of_frame_lengths
#print axioms short_basis_of_frame_pool

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
