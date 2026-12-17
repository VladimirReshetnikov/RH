import IPRADerivations.Foundations.RuntimePermutationPrefix
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialPadding
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphSlices

/-! # Changing a prefix and scaling the rest of a polynomial table

Apply the rational coordinate matrix to the selected columns and a
polynomial scalar to every auxiliary column. Both parts are stored
with degree bound d + d. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalMixedColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalArithmetic (select select_one select_zero)
open RationalGraphColumns (changeTable)
open RationalPolynomialPadding (pad)
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (flag short long)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def mixedCell (A C X d k t i : PTm n) :=
  select (flag k i) (RationalPolynomialProductGaussianEmbedding.product (cell A t i) X d d)
    (cell C t i)

private def mixedBody : PTm 3 :=
  let p := fstT (var 2)
  let q := sndT (var 2)
  mixedCell (fstT p) (sndT p) (fstT q) (fstT (sndT q)) (sndT (sndT q)) (var 0) (var 1)

def mixed (A B X h k l d : PTm n) :=
  let C := pad (changeTable A B h k k d) d h k
  table mixedBody h l (pairT (pairT A C) (pairT X (pairT d k)))

ipra_subst mixedCell
ipra_subst mixed

private theorem mixed_at (A B X h k l d t i : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l) :
    Γ ⊢[PRAAx] cell (mixed A B X h k l d) t i ≐
      mixedCell A (pad (changeTable A B h k k d) d h k) X d k t i := by
  let C := pad (changeTable A B h k k d) d h k
  refine (table_lookup mixedBody h l (pairT (pairT A C) (pairT X (pairT d k))) t i ht hi).eqTrans ?_
  ipra_eval [mixedBody]

theorem mixed_short (A B X h k l d t i : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] cell (mixed A B X h k l d) t i ≐ cell (pad (changeTable A B h k k d) d h k) t i :=
  (mixed_at _ _ _ _ _ _ _ _ _ ht (lt_of_lt_of_le hi hk)).eqTrans (select_one _ _ _ (short _ _ hi))

theorem mixed_long (A B X h k l d t i : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] cell (mixed A B X h k l d) t i ≐
      RationalPolynomialProductGaussianEmbedding.product (cell A t i) X d d :=
  (mixed_at _ _ _ _ _ _ _ _ _ ht hi).eqTrans (select_zero _ _ _ (long _ _ hj))

#print axioms mixed_short
#print axioms mixed_long

end LeanProofs.IPRA.Analysis.RationalMixedColumns
