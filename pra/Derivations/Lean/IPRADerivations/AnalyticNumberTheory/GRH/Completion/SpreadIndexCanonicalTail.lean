import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalTail
import IPRADerivations.Analysis.Polynomials.Products.RationalSplitColumns
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCanonical

/-! # Auxiliary columns of the canonical stacks

When at least one column is selected, the prescribed volume acts
entirely inside the selected part of the right stack. The original
tail weights and a complementary weight for gamma suffice for the
auxiliary columns after both reductions. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalConstantMatrix (buffer)
open RationalDivision (reciprocal)
open RationalGraphColumns (sliceMaps)
open RationalIntegralBuffers (coefficients)
open RationalIntegralColumns (auxiliary_buffer auxiliary_split)
open RationalPolynomialDiagonal (weighted_product_tail)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (resize scaledBuffer weighted_compressed_tail)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q W L k b c g E F : PTm n}

theorem adjusted_right_tail (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] coefficients p a.modulus a.degree)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) (hk : Γ ⊢[PRAAx] le one k)
    (src : Γ ⊢[PRAAx] weightedTail p b a.right a.rowCount k a.columnCount a.entryDegree) :
    Γ ⊢[PRAAx] weightedTail p b (adjustedRight a d) a.rowCount k a.columnCount d := by
  have short := weighted_compressed_tail d hp hm hf src
  have changed := weighted_product_tail (resize a.Z a.degree d) hp hk short
  ipra_rw [← hw] at changed using [subst_weightedTail]
  exact weighted_compressed_tail d hp hm hf changed

theorem canonical_auxiliary (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] coefficients p a.modulus a.degree)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) (hk : Γ ⊢[PRAAx] le one k)
    (hc : Γ ⊢[PRAAx] nonzero c) (inv : Γ ⊢[PRAAx] multiply b g ≐ reciprocal c)
    (left : Γ ⊢[PRAAx] weightedTail p c a.left a.rowCount k a.columnCount a.entryDegree)
    (right : Γ ⊢[PRAAx] weightedTail p b a.right a.rowCount k a.columnCount a.entryDegree)
    (gamma : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p g a.gamma a.degree) :
    Γ ⊢[PRAAx] auxiliary p (shortened a a.left d) (buffer c d) a.rowCount k a.columnCount d ⋏
      auxiliary p (adjustedRight a d) (scaledBuffer a.gamma a.degree (reciprocal c) d)
        a.rowCount k a.columnCount d :=
  .andI (auxiliary_buffer hp hc (weighted_compressed_tail d hp hm hf left))
    (auxiliary_split hp hc inv (adjusted_right_tail a d hp hm hf hw hk right) gamma)

theorem canonical_columns (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] coefficients p a.modulus a.degree)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) (hk : Γ ⊢[PRAAx] le one k)
    (hc : Γ ⊢[PRAAx] nonzero c) (inv : Γ ⊢[PRAAx] multiply b g ≐ reciprocal c)
    (left : Γ ⊢[PRAAx] weightedTail p c a.left a.rowCount k a.columnCount a.entryDegree)
    (right : Γ ⊢[PRAAx] weightedTail p b a.right a.rowCount k a.columnCount a.entryDegree)
    (gamma : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p g a.gamma a.degree)
    (mapL : Γ ⊢[PRAAx] sliceMaps p q (shortened a a.left d) E W a.rowCount L k d)
    (mapR : Γ ⊢[PRAAx] sliceMaps p q (adjustedRight a d) F W a.rowCount L k d) :
    Γ ⊢[PRAAx] (canonicalData a d c E F).columns a p q W L k :=
  .andI hf (.andI mapL (.andI mapR (canonical_auxiliary a d hp hm hf hw hk hc inv left right gamma)))

#print axioms adjusted_right_tail
#print axioms canonical_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
