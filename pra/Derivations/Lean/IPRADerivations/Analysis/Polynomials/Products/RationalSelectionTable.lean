import IPRADerivations.Analysis.Polynomials.Products.RationalProductResponse

/-! # Coordinate tables with a prescribed selected prefix

Insert the columns chosen by B before an independent table of
auxiliary columns. Either table orientation gives the same sampled
coordinates on the prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalBlockMatrices (hcatMat subst_hcatMat hcatMat_left hcatMat_right)
open RationalGraphColumns (changeTable subst_changeTable responseValues)
open RationalPolynomialDot (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k l i j : PTm n}

def selection (D B Y l m k d : PTm n) :=
  hcatMat (changeTable D B l m k d) Y l k (monus l k)

ipra_subst selection [subst_hcatMat,subst_changeTable]

theorem selection_at (D B Y m d : PTm n)
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (selection D B Y l m k d) i j ≐ cell (changeTable D B l m k d) i j :=
  hcatMat_left _ _ _ _ _ _ _ hi hj

theorem selection_aux (D B Y m d : PTm n)
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l) (low : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] cell (selection D B Y l m k d) i j ≐ cell Y i (monus j k) :=
  hcatMat_right _ _ _ _ _ _ _ hi low (lt_of_lt_of_le hj (Common.le_add_monus l k))

theorem selection_values (D B Y l m k d : PTm n) :
    Γ ⊢[PRAAx] responseValues (selection D B Y l m k d) D B l m k d := by
  unfold responseValues
  ipra_enter [hi,hj] using [subst_value,subst_cell,subst_selection,subst_changeTable]
  ipra_enter [] with [hi,hj] using [subst_value,subst_cell,subst_selection,subst_changeTable]
  exact RationalPolynomialDot.congr (selection_at _ _ _ _ _ hi hj)

theorem selection_transpose (D B Y m d : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    let Q := transpose (selection D B Y l m k d) l l
    Γ ⊢[PRAAx] responseValues (transpose Q l l) D B l m k d := by
  intro Q
  unfold responseValues
  ipra_enter [hi,hj] with [hk] using [Q,subst_value,subst_cell,subst_transpose,
    subst_selection,subst_changeTable]
  ipra_enter [] with [hi,hj,hk] using [subst_value,subst_cell,subst_transpose,
    subst_selection,subst_changeTable]
  have ltj := lt_of_lt_of_le hj hk
  exact RationalPolynomialDot.congr ((transpose_lookup _ _ _ _ _ hi ltj).eqTrans
    ((transpose_lookup _ _ _ _ _ ltj hi).eqTrans (selection_at _ _ _ _ _ hi hj)))

#print axioms selection_values
#print axioms selection_aux
#print axioms selection_transpose

end LeanProofs.IPRA.Analysis.RationalPolynomialMatrix
