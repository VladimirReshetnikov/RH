import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCanonicalGraph

/-! # Reserve the volume estimate on the first column only

Take the selected estimates on the original stacks after the graph
change. To insert the volume before that change, estimate a correction
supported on the first column. This needs no direct bound on any of
the other selected columns. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal divide)
open RationalGaussianEmbedding (scalarOne)
open RationalGraphColumns (S spec changeTable subst_changeTable weighted_compressed_change)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralColumns (weightedTail subst_weightedTail)
open RationalPolynomialDiagonal (weighted_first_change weighted_resize_rows)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (weighted_compressed_interval)
open RationalWeightedLocal (weighted coefficients)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q W L k b c g w : PTm n}

theorem adjusted_right_graph (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p a.modulus a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hk : Γ ⊢[PRAAx] le one k) (hl : Γ ⊢[PRAAx] le k a.columnCount)
    (hn : Γ ⊢[PRAAx] nonzero w) (unit : Γ ⊢[PRAAx] weighted p w scalarOne)
    (vol : Γ ⊢[PRAAx] coefficients p w a.volume a.degree)
    (src : Γ ⊢[PRAAx] weightedTail p q
      (changeTable a.right (S W L k) a.rowCount k k a.entryDegree) a.rowCount zero k a.entryDegree)
    (first : Γ ⊢[PRAAx] weightedTail p (divide q w) a.right a.rowCount zero one a.entryDegree) :
    Γ ⊢[PRAAx] weightedTail p q
      (changeTable (adjustedRight a d) (S W L k) a.rowCount k k d) a.rowCount zero k d := by
  have short := weighted_compressed_change d hp hm hd hf hl src
  have first' := weighted_compressed_interval d hp hm hf (le_trans hk hl) first
  have hb := integral_of_integer hp (spec W L k).andE₁
  have e := weighted_first_change hp hk hl hb short hn unit (weighted_resize_rows d hp vol) first'
  ipra_rw [← hw] at e using [subst_weightedTail,subst_changeTable]
  exact weighted_compressed_change d hp hm hd hf hl e

theorem canonical_first (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p a.modulus a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hk : Γ ⊢[PRAAx] le one k) (hl : Γ ⊢[PRAAx] le k a.columnCount)
    (hc : Γ ⊢[PRAAx] nonzero c) (inv : Γ ⊢[PRAAx] multiply b g ≐ reciprocal c)
    (left : Γ ⊢[PRAAx] weightedTail p c a.left a.rowCount k a.columnCount a.entryDegree)
    (right : Γ ⊢[PRAAx] weightedTail p b a.right a.rowCount k a.columnCount a.entryDegree)
    (gamma : Γ ⊢[PRAAx] coefficients p g a.gamma a.degree)
    (hn : Γ ⊢[PRAAx] nonzero w) (unit : Γ ⊢[PRAAx] weighted p w scalarOne)
    (vol : Γ ⊢[PRAAx] coefficients p w a.volume a.degree)
    (selL : Γ ⊢[PRAAx] weightedTail p q
      (changeTable a.left (S W L k) a.rowCount k k a.entryDegree) a.rowCount zero k a.entryDegree)
    (selR : Γ ⊢[PRAAx] weightedTail p q
      (changeTable a.right (S W L k) a.rowCount k k a.entryDegree) a.rowCount zero k a.entryDegree)
    (first : Γ ⊢[PRAAx] weightedTail p (divide q w) a.right a.rowCount zero one a.entryDegree) :
    Γ ⊢[PRAAx] (canonicalData a d c zero zero).clears a p q W L k :=
  canonical_graph a d hp hm hf hd hw hk hl hc inv left right gamma selL
    (adjusted_right_graph a d hp hm hf hd hw hk hl hn unit vol selR first)

#print axioms adjusted_right_graph
#print axioms canonical_first

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
