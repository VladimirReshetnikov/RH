import IPRADerivations.Analysis.Polynomials.Products.RationalSplitColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformComparison

/-! # Two selected reserves on one local graph

Each selected block contributes its entire reserve once per
column. The scalar factors can be tested before the graph change,
and no first-column or integrality test on the change is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalConstantMatrix (buffer)
open RationalDivision (divide reciprocal)
open RationalGraphColumns (S changeTable)
open RationalIntegralColumns (weightedTail auxiliary_buffer auxiliary_split)
open RationalPolynomialDiagonal (compressed_change compressed_tail)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (scaledBuffer)
open RationalWeightedLocal (weighted coefficients constant)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q W L k b c g x y u v : PTm n}

def uniformData (a : Data n) (x y k d c : PTm n) : MixedData n where
  d := d
  left := uniformStack a a.left x k d
  right := uniformStack a a.right y k d
  gammaLeft := buffer c d
  gammaRight := scaledBuffer a.gamma a.degree (reciprocal c) d
  mapLeft := zero
  mapRight := zero

theorem uniform_graph (a : Data n) (d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p a.modulus a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (hc : Γ ⊢[PRAAx] nonzero c) (inv : Γ ⊢[PRAAx] multiply b g ≐ reciprocal c)
    (left : Γ ⊢[PRAAx] weightedTail p c a.left a.rowCount k a.columnCount a.entryDegree)
    (right : Γ ⊢[PRAAx] weightedTail p b a.right a.rowCount k a.columnCount a.entryDegree)
    (gamma : Γ ⊢[PRAAx] coefficients p g a.gamma a.degree)
    (vol : Γ ⊢[PRAAx] uniformVolume a x y k)
    (hu : Γ ⊢[PRAAx] nonzero u) (hx : Γ ⊢[PRAAx] weighted p u x)
    (hv : Γ ⊢[PRAAx] nonzero v) (hy : Γ ⊢[PRAAx] weighted p v y)
    (selL : Γ ⊢[PRAAx] weightedTail p (divide q u)
      (changeTable a.left (S W L k) a.rowCount k k a.entryDegree) a.rowCount zero k a.entryDegree)
    (selR : Γ ⊢[PRAAx] weightedTail p (divide q v)
      (changeTable a.right (S W L k) a.rowCount k k a.entryDegree) a.rowCount zero k a.entryDegree) :
    Γ ⊢[PRAAx] (uniformData a x y k d c).clears a p q W L k := by
  have cmp := uniform_comparisons a x y k d hm hd hw hk vol hc
  have first := compressed_change hp hm hd hf hk hu (constant d hp hx) selL
  have second := compressed_change hp hm hd hf hk hv (constant d hp hy) selR
  have aL := auxiliary_buffer (d := d) hp hc (compressed_tail (buffer x d) d hp hm hf left)
  have aR := auxiliary_split (d := d) hp hc inv (compressed_tail (buffer y d) d hp hm hf right) gamma
  exact .andI hw (.andI cmp (.andI hf (.andI first (.andI second (.andI aL aR)))))

#print axioms uniform_graph

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
