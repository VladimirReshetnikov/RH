import IPRADerivations.Analysis.Polynomials.Products.RationalCompressedWeights
import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalGraph
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDotRows

/-! # Scaling selected columns modulo a monic polynomial

Reduce, scale only the first k columns, and reduce again. A common
factor on the selected columns preserves an estimate taken after
a rational change of coordinates. The remaining columns retain
their own weight. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalArithmetic (select_zero)
open RationalDivision (divide)
open RationalGraphColumns (changeTable weighted_compressed_change)
open RationalIntegralColumns (weightedTail)
open RationalPolynomialDot (value matchedColumns same_dot_of_reversed sameDot_at)
open RationalPolynomialMatrix (product subst_product)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (compressedTable subst_compressedTable weighted_compressed_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p b w P X B F m d e h k l r t i j : PTm n}

theorem symmetric (X d t : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l) :
    Γ ⊢[PRAAx] cell (diagonal X d t l) i j ≐ cell (diagonal X d t l) j i := by
  ipra_cases eq_or_ne i j as [eq,ne] with [hi,hj]
  · ipra_rw [eq] using [GaussianPolynomialDeterminantTerms.subst_cell]
  · refine (lookup _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (lookup _ _ _ _ _ _ hj hi).eqSymm)
    unfold coordinate
    exact (select_zero _ _ _ (eqb_of_ne ne)).eqTrans (select_zero _ _ _ (eqb_of_ne (Order.ne_symm ne))).eqSymm

theorem transpose_product (P X d t z : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j l) :
    let D := diagonal X d t l
    Γ ⊢[PRAAx] value (cell (product P D d h l l) i j) (d+d) z ≐
      value (cell (product D (transpose P h l) d l l h) j i) (d+d) z := by
  intro D
  refine Prf.eqTrans ?_ (RationalPolynomialDot.congr
    (RationalPolynomialMatrix.lookup D _ _ _ _ _ _ _ hj hi)).eqSymm
  refine sameDot_at _ (same_dot_of_reversed
    (RationalPolynomialMatrix.lookup P D _ _ _ _ _ _ hi hj) ?_)
  unfold matchedColumns
  ipra_enter [hu] with [hj] using [D,subst_diagonal,subst_transpose]
  exact .andI (.eqRefl _) ((symmetric _ _ _ hu hj).eqTrans (transpose_lookup _ _ _ _ _ hu hj).eqSymm)

def compressedPrefix (F m P X h k l e d : PTm n) :=
  let A := compressedTable F m P h l e d
  compressedTable F m (product A (diagonal X d k l) d h l l) h l (d+d) d

ipra_subst compressedPrefix [subst_compressedTable,subst_product,subst_diagonal]

theorem compressed_change (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le m (succ d)) (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (hk : Γ ⊢[PRAAx] le k l) (hn : Γ ⊢[PRAAx] nonzero w)
    (hx : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p w X (succ d))
    (src : Γ ⊢[PRAAx] weightedTail p (divide b w) (changeTable P B h k r e) h t r e) :
    Γ ⊢[PRAAx] weightedTail p b
      (changeTable (compressedPrefix F m P X h k l e d) B h k r d) h t r d :=
  weighted_compressed_change d hp hm hd hf hk (weighted_changed_quotient hp hk hn hx
    (weighted_compressed_change d hp hm hd hf hk src))

theorem compressed_tail (X d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (src : Γ ⊢[PRAAx] weightedTail p b P h k l e) :
    Γ ⊢[PRAAx] weightedTail p b (compressedPrefix F m P X h k l e d) h k l d :=
  weighted_compressed_tail d hp hm hf
    (weighted_product_tail X hp (le_refl k) (weighted_compressed_tail d hp hm hf src))

#print axioms transpose_product
#print axioms compressed_change
#print axioms compressed_tail

end LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
