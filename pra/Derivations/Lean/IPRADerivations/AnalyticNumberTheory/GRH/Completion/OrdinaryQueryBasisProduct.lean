import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompletedBasisBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormalizedProduct

/-! # Constructing the real comparison product from short columns

The initial columns and the diagonal of the metric have different
bounds. Choose the extra columns by basis completion and use the
full Gram determinant together with a volume multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 5550000
set_option maxRecDepth 54900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded subst_bounded)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalDivision (divide)
open RationalGaussianEmbedding (embed normalized_product_bound)
open RationalGramBound (ratio)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (colVec completeBasis completeBasis_gram_bounded)
open RationalPositiveDefiniteInverse (quadForm)
open RationalPrimeValuation (nonzero nonzero_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e G X y : PTm 1)

def shortColumnBounds :=
  let m := e*v
  let u := e*r
  symmetric G m ⋏ positivePivots G m ⋏ positivePivots (metricGram G X m u) u ⋏
    Fm.all (lt (var 0) (Syn.shift u) ⟶
      rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift X) (Syn.shift m) (var 0)) (Syn.shift m))
        (Syn.shift (ratio (shortCapNum q) (shortCapDen q)))) ⋏
    Fm.all (lt (var 0) (Syn.shift m) ⟶
      rationalLE (cell (Syn.shift G) (var 0) (var 0))
        (Syn.shift (ratio (auxiliaryNum q) (auxiliaryDen q))))

def shortBasisBounds :=
  shortColumnBounds q r v e G X ⋏
    nonzero y ⋏ bounded (embed (divide y (chosenLift q v e))) one one

theorem product_of_short_basis
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one e) (hv : Γ ⊢[PRAAx] le one v)
    (h : Γ ⊢[PRAAx] shortBasisBounds q r v e G X y) :
    let m := e*v
    let Y := completeBasis G X m (e*r)
    let Q := multiply (determinant (gramMatrix G Y m) m) y
    Γ ⊢[PRAAx] nonzero (determinant G m) ⋏ nonzero (determinant Y m) ⋏
      nonzero Q ⋏ shortProductBound q r v e Q := by
  intro m Y Q
  unfold shortBasisBounds at h
  ipra_rcases h as ⟨cols,nz,small⟩
  unfold shortColumnBounds at cols
  ipra_rcases cols as ⟨sym,pos,indep,short,diag⟩
  let w := clearingPair q r v e (determinant (gramMatrix G Y m) m) y
  have hb := (short_column_rate q w hN guard he hv).andE₁.andE₂
  have hf := (auxiliary_sample_ratio (Γ := Γ) q).andE₁.andE₂
  have hden : Γ ⊢[PRAAx] le one (frameDen q r v e) :=
    Common.one_le_mul _ _ (pw_one_le hb _) (pw_one_le hf _)
  have built := completeBasis_gram_bounded G X m (e*r) _ _ _ _ sym pos indep short diag hb hf
  have cap : Γ ⊢[PRAAx] bounded (embed (determinant (gramMatrix G Y m) m))
      (frameNum q r v e) (frameDen q r v e) := by
    unfold frameNum frameDen
    ipra_rw [← Common.monus_scale v r e] using [subst_bounded]
    exact built.andE₂.andE₂
  exact .andI (symmetric_positive_nonzero _ _ sym pos) (.andI built.andE₁
    (.andI (nonzero_multiply built.andE₂.andE₁ nz) (normalized_product_bound hden cap small)))

#print axioms product_of_short_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
