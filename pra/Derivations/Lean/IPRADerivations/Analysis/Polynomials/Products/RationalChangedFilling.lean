import IPRADerivations.Analysis.Polynomials.Products.RationalConstantTranspose
import IPRADerivations.Analysis.Polynomials.Products.RationalChangedDot

/-! # A constant left factor and a constant right change on a polynomial row

A row in a larger table may be any row of a rational matrix applied
to polynomial columns. Move the right change past this left factor
and use the separate local weights. Only the selected input columns
and a single resulting column enter the calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8900

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open RationalArithmetic (multiply)
open RationalGraphColumns (changeTable)
open RationalIntegralColumns (weightedTail)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (integralRect)
open RationalPolynomialDot (value)
open RationalPolynomialMatrix (sample sample_at subst_sample)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalWeightedDot (column tail_column)
open RationalWeightedLocal (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalConstantTranspose

variable {p u v F D A B h b N k l i r j d : PTm n}

def linearRow (A F D d b N k i r : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  cell (Syn.shift A) (Syn.shift i) (var 0) ≐
    linear (Syn.shift F) (Syn.shift D) (Syn.shift d) (Syn.shift b) (Syn.shift N) (Syn.shift r) (var 0))

ipra_subst linearRow [Syn.shift_subst,Syn.subst_shift,subst_cell,subst_linear]

theorem linearRow_at (row : Γ ⊢[PRAAx] linearRow A F D d b N k i r) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell A i j ≐ linear F D d b N r j := by
  ipra_elim row at j with [hj] using [linearRow,subst_cell,subst_linear]

theorem linear_dot_row (row : Γ ⊢[PRAAx] linearRow A F D d b N k i r) :
    Γ ⊢[PRAAx] RationalPolynomialDot.dotRow A (filling F d b N) D d N k i r := by
  unfold RationalPolynomialDot.dotRow
  ipra_enter [hj] with [row] using [subst_linearRow,subst_filling,RationalPolynomialDot.subst_sameDot]
  exact RationalPolynomialDot.same_dot_of_eq (linearRow_at row hj)

theorem sampled_linear (F D d N k z : PTm n) (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (linear F D d b N r j) (d+d) z ≐
      cell (rightMap (matrix F b N) (sample D d N k z) b N k) r j := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hr hj).eqSymm
  refine linear_evaluation _ _ _ _ _ _ _ _ _ hr ?_
  ipra_enter [ht] with [hj] using [subst_sample]
  exact sample_at _ _ _ ht hj

theorem changed_linear (B z : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j l)
    (row : Γ ⊢[PRAAx] linearRow A F D d b N k i r) :
    Γ ⊢[PRAAx] value (cell (changeTable A B h k l (d+d)) i j) (d+d) z ≐
      value (linear F (changeTable D B N k l d) d b N r j) (d+d) z :=
  RationalPolynomialDot.changed_dot_at B z hi hr hj (linear_dot_row row)

theorem weighted_changed_linear (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] integralRect p (scaleMat u F b N) b N)
    (hi : Γ ⊢[PRAAx] lt i h) (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j l)
    (row : Γ ⊢[PRAAx] linearRow A F D d b N k i r)
    (col : Γ ⊢[PRAAx] column p v (changeTable D B N k l d) N d j) :
    Γ ⊢[PRAAx] coefficients p (multiply u v) (cell (changeTable A B h k l (d+d)) i j) (succ (d+d)) :=
  RationalPolynomialDot.weighted_changed_dot hp hi hj (linear_dot_row row)
    (tail_column (weighted_filling d hp hf) hr (zero_le _)) col

theorem weighted_changed_row (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] integralRect p (scaleMat u F b N) b N)
    (hi : Γ ⊢[PRAAx] lt i h) (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j l)
    (row : Γ ⊢[PRAAx] linearRow A F D d b N k i r)
    (cols : Γ ⊢[PRAAx] weightedTail p v (changeTable D B N k l d) N zero l d) :
    Γ ⊢[PRAAx] coefficients p (multiply u v) (cell (changeTable A B h k l (d+d)) i j) (succ (d+d)) :=
  weighted_changed_linear hp hf hi hr hj row (tail_column cols hj (zero_le _))

#print axioms changed_linear
#print axioms weighted_changed_linear
#print axioms weighted_changed_row

end RationalConstantTranspose

end LeanProofs.IPRA.Analysis
