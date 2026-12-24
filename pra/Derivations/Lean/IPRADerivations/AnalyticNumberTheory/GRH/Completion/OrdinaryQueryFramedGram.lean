import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFloorPrice
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmEquality
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramEstimate

/-! # Price the original Gram norm by short and auxiliary columns

A rational frame for the whole determinant may use another code for
the same norm. Its short cap is priced at the diagram scale and its
auxiliary cap at the clearing denominator. Both use the original
degree, before copying the determinant for each lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArgmin (rationalEq)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalGramBound (ratio)
open RationalGramDiagonal (positiveWeights certified)
open RationalGramFrame (framed)
open RationalGramLogBound (blockPrice certified_floor)
open RationalLogarithmRate (under under_rationalEq)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalDeterminantProduct (columnNumerator columnWeight)
open TerminalRateClearing (denominator)
open TerminalRateProjectedColumn (auxiliary)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def framePrice :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := w.factors.precision q
  let D := denominator s cutoffCoordinate t B
  let c := w.factors.price q
  let W := columnWeight s c.horizon
  let N := columnNumerator s t B (fieldDiscriminant s) c.mesh c.horizon
  blockPrice w.degree w.dimension w.rank W (D*pw cutoffCoordinate (num 99)) N (auxiliary s t B)

theorem estimate_of_frame (weights : PTm 2) (L Y p a b u v : PTm 1) (α : ZT 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension)
    (hr : Γ ⊢[PRAAx] le w.rank w.dimension) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let B := w.factors.precision q
    let D := denominator s cutoffCoordinate t B
    let c := w.factors.price q
    let W := columnWeight s c.horizon
    let N := columnNumerator s t B (fieldDiscriminant s) c.mesh c.horizon
    let m := w.degree*w.dimension
    let r := w.degree*w.rank
    let A := framed (matrix L m m) Y m m
    (Γ ⊢[PRAAx] positiveWeights weights m p) →
    (Γ ⊢[PRAAx] nonzero (determinant L m)) →
    (Γ ⊢[PRAAx] nonzero (determinant Y m)) →
    (Γ ⊢[PRAAx] rationalEq w.gram (determinant (gramMatrix (certified weights L m p) Y m) m)) →
    (Γ ⊢[PRAAx] shortColumns weights A m r p (ratio a b)) →
    (Γ ⊢[PRAAx] auxiliaryColumns weights A m m r p (ratio u v)) →
    (Γ ⊢[PRAAx] under a b W α) →
    (Γ ⊢[PRAAx] under u v D (auxiliary s t B)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat D*(α+ZT.ofNat (two*W)))
      (N+ZT.ofNat (W*(D*pw cutoffCoordinate (num 99))))) →
    (Γ ⊢[PRAAx] nonzero w.gram ⋏ w.gramEstimate q (w.framePrice q)) := by
  intro s t B D c W N m r A pos hl hy eq short aux left right fit
  ipra_rcases gram_scales w q guard as ⟨hd,hw⟩
  have h := certified_floor weights L Y w.degree w.dimension w.rank p a b u v W D
    (D*pw cutoffCoordinate (num 99)) N α (auxiliary s t B) he hv hr hd hw pos hl hy
    short aux left right fit
  have log := under_rationalEq eq h.andE₂.andE₁
  exact .andI log.andE₁.andE₁ (.andI log h.andE₂.andE₂)

#print axioms estimate_of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
