import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCramerDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication

/-! For XG = I the product of X with the column replacement has
integral entries whenever X does. Its exceptional column is the
j-th basis vector. Taking determinants proves the Cramer clearing
law without requiring a nonzero determinant or division. -/

set_option autoImplicit false
set_option maxHeartbeats 85000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerColumn

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct
  scalar_body_at subst_scalarData)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralProduct (multiply total)
open SpreadNeighborIdentity (integral_entry)
open SpreadInducedAction (identity_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X G N i j k t : PTm n}

theorem product_hit (X G : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (matrixProduct X (replace G N t j) N) i t ≐ cell (rightMap X G N N N) i j := by
  refine (product_lookup _ _ _ _ _ hi ht).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [ht] using [subst_scalarData,subst_replace]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (hit _ _ hk ht)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem product_miss (G j : PTm n) (hx : Γ ⊢[PRAAx] integral X N)
    (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt k N) (h : Γ ⊢[PRAAx] neg (k ≐ t)) :
    Γ ⊢[PRAAx] integer (cell (matrixProduct X (replace G N t j) N) i k) := by
  ipra_rw [product_lookup _ _ _ _ _ hi hk] using [subst_integer]
  apply total
  ipra_enter [hr] with [hx,hi,hk,h] using [subst_integral,subst_integer,subst_scalarData,subst_replace]
  refine SpreadNeighborCoprimeClearing.replace (scalar_body_at _ _ _ _ _).eqSymm ?_
  exact multiply (SpreadNeighborResidueMatrix.entry hx hi hr)
    (integral_entry ((recode_congr (miss _ _ hr hk h)).eqTrans (recode_eq _ (delta_canonical _ _))))

theorem product (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integral (matrixProduct X (replace G N t j) N) N := by
  ipra_enter [hi,hk] with [hx,a,ht,hj] using [subst_integral,subst_identityCells,subst_rightMap,
    subst_integer,subst_cell,subst_matrixProduct,subst_replace]
  ipra_rcases eq_or_ne (var 0) (Syn.shift (Syn.shift t)) as h | h with [hx,a,ht,hj,hi,hk]
  · ipra_rw [h] using [subst_integer,subst_cell]
    exact integral_entry ((recode_congr (product_hit _ _ hi hj ht)).eqTrans (identity_at _ _ _ _ a hi hj))
  exact product_miss _ _ hx hi hk h

theorem cramer (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integer (qmul (scalarDet X N) (cell G t j)) := by
  have h := SpreadNeighborIntegralDeterminant.determinant (product hx a ht hj)
  exact SpreadNeighborCoprimeClearing.replace
    ((scalar_det_multiply _ _ _).eqTrans ((qmul_congr (.eqRefl _) (determinant _ _ ht)).eqTrans
      (qmul_recode_right _ _))) h

#print axioms cramer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerColumn
