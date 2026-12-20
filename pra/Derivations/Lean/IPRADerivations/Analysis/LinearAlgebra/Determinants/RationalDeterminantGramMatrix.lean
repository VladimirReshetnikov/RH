import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramFloor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose

/-!
# Determinant and signed prime bound for the matrix Bᵀ H B

Transposition commutes with the rational embedding cell by cell.
This lets us use the Gaussian transpose identity for the rational determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantGramMatrix

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalGaussianEmbedding (embed embed_congr embed_multiply embed_equal embed_eq_iff)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalMatrixProductDeterminant (product subst_product determinant_product)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative multiply_associative)
open RationalArgmin (rationalEq)
open RationalPrimeValuation (nonzero value congr_value nonzero_multiply nonzero_iff_of_rationalEq)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalDeterminantGramFloor (gramProduct gram_value gram_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem determinant_transpose (A m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (transpose A m m) m) (determinant A m) := by
  have cells : Γ ⊢[PRAAx] scalarCellsEqual (matrix (transpose A m m) m m)
      (transpose (matrix A m m) m m) m := by
    ipra_enter [hi,hj] using [scalarCellsEqual,scalarRowEqual,subst_matrix,subst_transpose,
      subst_cell,subst_valueEqual]
    refine equal_values_of_recode_equal _ _ (GaussianTranslatedNonconstant.recode_congr ?_)
    refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans ?_
    refine (embed_congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans ?_
    exact ((transpose_lookup _ _ _ _ _ hi hj).eqTrans (matrix_lookup _ _ _ _ _ hj hi)).eqSymm
  apply (embed_eq_iff _ _).iffMp
  exact (determinant_embedding _ _).eqTrans ((scalar_det_congr _ _ _ cells).eqTrans
    ((scalar_det_transpose _ _).eqTrans (determinant_embedding _ _).eqSymm))

private theorem embed_product (A B m x : PTm n)
    (h : Γ ⊢[PRAAx] embed (determinant A m) ≐ embed x) :
    Γ ⊢[PRAAx] embed (determinant (product A B m) m) ≐ embed (multiply x (determinant B m)) := by
  refine (embed_equal _ _ (determinant_product A B m)).eqTrans ?_
  exact (embed_multiply _ _).eqTrans ((qmul_congr h (.eqRefl _)).eqTrans (embed_multiply _ _).eqSymm)

def gramMatrix (H B m : PTm n) := product (product (transpose B m m) H m) B m
ipra_subst gramMatrix

/-- The rational identity holds without any nonzero or primality assumptions. -/
theorem determinant_gram (H B m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (gramMatrix H B m) m) (gramProduct H B m) := by
  have tr := embed_equal (Γ := Γ) _ _ (determinant_transpose B m)
  have left := (embed_product _ H m _ tr).eqTrans (embed_congr (multiply_commutative _ _))
  exact (embed_eq_iff _ _).iffMp
    ((embed_product _ B m _ left).eqTrans (embed_congr (multiply_associative _ _ _)))

/-- The Gram determinant is nonzero when the form and the change of basis are nonsingular. -/
theorem gram_matrix_nonzero {H B m : PTm n}
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H B m) m) :=
  (nonzero_iff_of_rationalEq (determinant_gram H B m)).iffMpr
    (nonzero_multiply hH (nonzero_multiply hB hB))

theorem gram_matrix_value (p H B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H B m) m) ⋏
      ZT.eq (value p (determinant (gramMatrix H B m) m))
        (value p (determinant H m) + ZT.ofNat two * value p (determinant B m)) := by
  have gram := gram_value p H B m hp hH hB
  have eq := congr_value _ _ _ hp gram.andE₁ (determinant_gram H B m)
  exact .andI eq.andE₁ (ZT.derive ((ZT.toZ_eq eq.andE₂).trans (ZT.toZ_eq gram.andE₂)))

theorem gram_matrix_floor (p H D B V m : PTm n) (g t e gain : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hD : Γ ⊢[PRAAx] nonzero (determinant D m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hV : Γ ⊢[PRAAx] nonzero (determinant V m))
    (h : Γ ⊢[PRAAx] integralMatrix p (product (product D B m) V m) m)
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H m)))
    (ht : Γ ⊢[PRAAx] zle (value p (determinant D m)) t)
    (he : Γ ⊢[PRAAx] zle (value p (determinant V m)) (e - gain)) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (gain - e - t)) (value p (determinant (gramMatrix H B m) m)) := by
  have gram := gram_value p H B m hp hH hB
  have eq := congr_value _ _ _ hp gram.andE₁ (determinant_gram H B m)
  have bound := gram_floor p H D B V m g t e gain hp hH hD hB hV h hg ht he
  ipra_zle zsl bound with ZT.toZ_eq eq.andE₂

#print axioms determinant_transpose
#print axioms subst_gramMatrix
#print axioms determinant_gram
#print axioms gram_matrix_nonzero
#print axioms gram_matrix_value
#print axioms gram_matrix_floor

end LeanProofs.IPRA.Analysis.RationalDeterminantGramMatrix
