import IPRADerivations.Analysis.Polynomials.Products.RationalCompressedWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCanonicalPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCanonicalTail

/-! # Graph estimates for the two computed stacks

The selected columns can use the gains of the graph without producing
a factorization for every slice. Monic reduction commutes with that
graph. The original auxiliary estimates are independent of the graph. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal divide)
open RationalGaussianEmbedding (scalarOne)
open RationalGraphColumns (S changeTable weighted_graph weighted_compressed_change)
open RationalIntegralColumns (weightedTail)
open RationalPrimeValuation (nonzero)
open RationalWeightedLocal (weighted coefficients)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q W L k b c g w : PTm n}

theorem canonical_graph (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p a.modulus a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hk : Γ ⊢[PRAAx] le one k) (hl : Γ ⊢[PRAAx] le k a.columnCount)
    (hc : Γ ⊢[PRAAx] nonzero c) (inv : Γ ⊢[PRAAx] multiply b g ≐ reciprocal c)
    (left : Γ ⊢[PRAAx] weightedTail p c a.left a.rowCount k a.columnCount a.entryDegree)
    (right : Γ ⊢[PRAAx] weightedTail p b a.right a.rowCount k a.columnCount a.entryDegree)
    (gamma : Γ ⊢[PRAAx] coefficients p g a.gamma a.degree)
    (selL : Γ ⊢[PRAAx] weightedTail p q
      (changeTable a.left (S W L k) a.rowCount k k a.entryDegree) a.rowCount zero k a.entryDegree)
    (selR : Γ ⊢[PRAAx] weightedTail p q
      (changeTable (adjustedRight a d) (S W L k) a.rowCount k k d) a.rowCount zero k d) :
    Γ ⊢[PRAAx] (canonicalData a d c zero zero).clears a p q W L k := by
  have cmp := canonical_pair a d c hm hd hw (le_trans hk hl) hc
  have aux := canonical_auxiliary a d hp hm hf hw hk hc inv left right gamma
  have first := weighted_compressed_change d hp hm hd hf hl selL
  exact .andI hw (.andI cmp (.andI hf (.andI first (.andI selR aux))))

theorem canonical_direct (a : Data n) (d W L : PTm n)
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
    (selL : Γ ⊢[PRAAx] weightedTail p q a.left a.rowCount zero k a.entryDegree)
    (selR : Γ ⊢[PRAAx] weightedTail p (divide q w) a.right a.rowCount zero k a.entryDegree) :
    Γ ⊢[PRAAx] (canonicalData a d c zero zero).clears a p q W L k :=
  canonical_graph a d hp hm hf hd hw hk hl hc inv left right gamma (weighted_graph W L hp selL)
    (weighted_graph W L hp (adjusted_right_prefix a d hp hm hf hw hl hn unit vol selR))

#print axioms canonical_graph
#print axioms canonical_direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
