import IPRADerivations.Analysis.Polynomials.Products.RationalSelectionTable
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedDot

/-! # Local weights after adjoining selected polynomial columns

A test on the auxiliary table controls the suffix of the selection
independently of the chosen prefix. Multiplying by a frame combines
the two weights, including when the selection is stored transposed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArithmetic (multiply)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalWeightedLocal (subst_coefficients)
open RationalWeightedDot (product_tail transpose_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b P T Y h k l d : PTm n}

theorem RationalIntegralColumns.double_transpose
    (src : Γ ⊢[PRAAx] weightedTail p b P h k l d) :
    Γ ⊢[PRAAx] weightedTail p b (transpose (transpose P h l) l h) h k l d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,hk] with [src] using [subst_weightedTail,subst_cell,subst_coefficients,subst_transpose]
  ipra_rw [transpose_lookup _ _ _ _ _ hi hj,transpose_lookup _ _ _ _ _ hj hi] using [subst_coefficients]
  exact weighted_at src hi hj hk

namespace RationalPolynomialMatrix

theorem selection_tail (D B m : PTm n)
    (src : Γ ⊢[PRAAx] weightedTail p b Y l zero (monus l k) d) :
    Γ ⊢[PRAAx] weightedTail p b (selection D B Y l m k d) l k l d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,hk] with [src] using [subst_weightedTail,subst_cell,subst_coefficients,subst_selection]
  ipra_rw [selection_aux _ _ _ _ _ hi hj hk] using [subst_coefficients]
  have lo := eq_add_of_le hk
  have hi' := eq_add_of_le (le_trans hk (le_of_lt hj))
  exact weighted_at src hi (by ipra_le! with [lo,hi',hj]) (zero_le _)

theorem selection_right (D B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (frame : Γ ⊢[PRAAx] weightedTail p a T h zero l d)
    (src : Γ ⊢[PRAAx] weightedTail p b Y l zero (monus l k) d) :
    Γ ⊢[PRAAx] weightedTail p (multiply a b)
      (product T (selection D B Y l m k d) d h l l) h k l (d+d) :=
  product_tail hp frame (selection_tail D B m src)

theorem selection_left (D B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (frame : Γ ⊢[PRAAx] weightedTail p a T h zero l d)
    (src : Γ ⊢[PRAAx] weightedTail p b Y l zero (monus l k) d) :
    let C := transpose (selection D B Y l m k d) l l
    Γ ⊢[PRAAx] weightedTail p (multiply a b)
      (transpose (product C (transpose T h l) d l l h) l h) h k l (d+d) :=
  transpose_tail hp frame (RationalIntegralColumns.double_transpose (selection_tail D B m src))

#print axioms selection_tail
#print axioms selection_left
#print axioms selection_right

end RationalPolynomialMatrix

end LeanProofs.IPRA.Analysis
