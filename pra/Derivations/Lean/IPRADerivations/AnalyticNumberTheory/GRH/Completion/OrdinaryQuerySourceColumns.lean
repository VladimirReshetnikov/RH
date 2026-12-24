import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompensatedVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCyclicColumn

/-! # A Gram estimate from bounds on the two blocks of columns

Multiply the short column bound by the original cyclic cap. The
logarithm test on the remaining factor no longer includes the cost
of that cap or either of the two rounding terms. The auxiliary block
still uses the projected column allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArgmin (rationalEq)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalGramBound (ratio)
open RationalGramDiagonal (positiveWeights certified)
open RationalGramFrame (framed)
open RationalLogarithmRate (under)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalDeterminantProduct (columnWeight)
open TerminalGainArchActualPrice (meshFloor)
open TerminalRateClearing (denominator)
open TerminalRateCyclicSourceCap (afterSource cyclicCap column_budget inputPrice)
open TerminalRateProjectedColumn (auxiliary)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def frameBounds (weights : PTm 2) (L Y p a b u v : PTm 1) :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let m := w.degree*w.dimension
  let r := w.degree*w.rank
  let A := framed (matrix L m m) Y m m
  let cap := cyclicCap s x t
  positiveWeights weights m p ⋏ nonzero (determinant L m) ⋏ nonzero (determinant Y m) ⋏
    rationalEq w.gram (determinant (gramMatrix (certified weights L m p) Y m) m) ⋏
    shortColumns weights A m r p (ratio (zabs (numeratorOf cap)*a) (denominatorOf cap*b)) ⋏
    auxiliaryColumns weights A m m r p (ratio u v)

def frameInputs (weights : PTm 2) (L Y p a b u v : PTm 1) :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let B := w.factors.precision q
  let D := denominator s x t B
  let c := w.factors.price q
  let W := columnWeight s c.horizon
  w.frameBounds q weights L Y p a b u v ⋏
    under a b W (afterSource s t B (fieldDiscriminant s) c.mesh c.horizon) ⋏
    under u v D (auxiliary s t B)

theorem estimate_of_columns (weights : PTm 2) (L Y p a b u v : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension)
    (hr : Γ ⊢[PRAAx] le w.rank w.dimension)
    (h : Γ ⊢[PRAAx] w.frameInputs q weights L Y p a b u v) :
    Γ ⊢[PRAAx] nonzero w.gram ⋏ w.gramEstimate q (w.framePrice q) := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let B := w.factors.precision q
  let I := fieldDiscriminant s
  let c := w.factors.price q
  let cap := cyclicCap s x t
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have clock := w.principal_bounds q hN guard
  have hm : Γ ⊢[PRAAx] le one c.mesh := le_trans (by ipra_le! using [meshFloor]) clock.andE₁
  have budget := column_budget s t B I c.mesh c.horizon src.andE₁ src.andE₂ (modulus_six q)
    (le_trans (le_add_right _ _) guard.andE₂.andE₂) (Common.one_le_succ _) hm clock.andE₂.andE₂.andE₁
  dsimp only [frameInputs,frameBounds] at h
  ipra_rcases h as ⟨bounds,left,right⟩
  ipra_rcases bounds as ⟨pos,hl,hy,eq,short,aux⟩
  have full := RationalLogarithmRate.product (w.gram_scales q guard).andE₂ budget.andE₁ left
  exact w.estimate_of_frame q weights L Y p (zabs (numeratorOf cap)*a) (denominatorOf cap*b) u v
    (inputPrice s x t c.mesh c.horizon+afterSource s t B I c.mesh c.horizon)
    guard he hv hr pos hl hy eq short aux full right budget.andE₂

#print axioms estimate_of_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
