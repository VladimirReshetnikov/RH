import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjusted

/-! # Selected columns of the canonical stacks

The left stack only undergoes monic reduction. On the right, reserve
a factor w of the desired weight for both the volume and the remaining
unit entries of the diagonal change. The auxiliary columns need no
estimates in either proof. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDivision (divide)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralBuffers (coefficients)
open RationalIntegralColumns (weightedTail subst_weightedTail)
open RationalPolynomialDiagonal (weighted_product_quotient weighted_resize_rows)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (weighted_compressed_interval)
open RationalWeightedLocal (weighted)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k b w : PTm n}

theorem shortened_left_prefix (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] coefficients p a.modulus a.degree)
    (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (src : Γ ⊢[PRAAx] weightedTail p b a.left a.rowCount zero k a.entryDegree) :
    Γ ⊢[PRAAx] weightedTail p b (shortened a a.left d) a.rowCount zero k d :=
  weighted_compressed_interval d hp hm hf hk src

theorem adjusted_right_prefix (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] coefficients p a.modulus a.degree)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (hn : Γ ⊢[PRAAx] nonzero w) (unit : Γ ⊢[PRAAx] weighted p w scalarOne)
    (vol : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p w a.volume a.degree)
    (src : Γ ⊢[PRAAx] weightedTail p (divide b w) a.right a.rowCount zero k a.entryDegree) :
    Γ ⊢[PRAAx] weightedTail p b (adjustedRight a d) a.rowCount zero k d := by
  have short := weighted_compressed_interval d hp hm hf hk src
  have changed := weighted_product_quotient one hp hk hn unit (weighted_resize_rows d hp vol) short
  ipra_rw [← hw] at changed using [subst_weightedTail]
  exact weighted_compressed_interval d hp hm hf hk changed

#print axioms shortened_left_prefix
#print axioms adjusted_right_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
