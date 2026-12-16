import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramCauchySchwarz
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

/-! # Rectangular weighted pairings over the rationals

Right multiplication by a diagonal metric scales each column of the
transpose. Its Gaussian embedding therefore acts as the weighted adjoint,
including when some weights vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalWeightedPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram
  (weightedAdjoint weighted_adjoint_at weightedGram subst_weightedAdjoint)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorGram (crossGram)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianScalarRectangularDeterminant (rectangular_product_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_congr embed_equal embed_multiply)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalGramDiagonal (metric weightList subst_metric)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (metric_eq_diagMat)
open RationalDivision (rationalEq_trans)
open private weight_list_lookup from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_left (w : PTm 2) (X b m x i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] cell (matrix (matMul (transpose X b m) (metric w b x) m b b) m b) i k ≐
      cell (weightedAdjoint w (matrix X b m) b m x) i k := by
  have eq := matMul_congr_right (transpose X b m) m b b (metric_eq_diagMat (Γ := Γ) w b x)
  have diag := rationalEq_trans (matEq_at eq hi hk)
    (matMul_diag_right _ (weightList w b x) m b i k hi hk)
  have col := (embed_congr (transpose_lookup X b m i k hi hk)).eqTrans
    ((point_embed _).eqSymm.eqTrans (point_congr (matrix_lookup X b m k i hk hi).eqSymm))
  refine (matrix_lookup _ _ _ _ _ hi hk).eqTrans ((embed_equal _ _ diag).eqTrans ?_)
  exact (embed_multiply _ _).eqTrans ((qmul_congr col (weight_list_lookup w b x k hk)).eqTrans
    ((qmul_commutative _ _).eqTrans (weighted_adjoint_at _ _ _ _ _ hi hk).eqSymm))

private theorem weighted_dot (w : PTm 2) (X Y b m x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (matMul (matMul (transpose X b m) (metric w b x) m b b) Y m b m) i j) ≐
      scalarDot (weightedAdjoint w (matrix X b m) b m x) (matrix Y b m) b i j := by
  refine (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ b _ _ ?_)
  ipra_enter [hk] with [hi] using [subst_scalarData,subst_matrix,subst_matMul,
    subst_transpose,subst_metric,subst_weightedAdjoint]
  have left := weighted_left w (Syn.shift X) _ _ (Syn.shift x) _ _ hi hk
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr left (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem weighted_pairing (w : PTm 2) (X Y b m x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (matMul (matMul (transpose X b m) (metric w b x) m b b) Y m b m) i j) ≐
      cell (crossGram w (matrix X b m) (matrix Y b m) b m x) i j :=
  (weighted_dot w X Y b m x i j hi hj).eqTrans (rectangular_product_lookup _ _ b m i j hi hj).eqSymm

theorem weighted_self (w : PTm 2) (X b m x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (matMul (matMul (transpose X b m) (metric w b x) m b b) X m b m) i j) ≐
      cell (weightedGram w (matrix X b m) b m x) i j :=
  (weighted_dot w X X b m x i j hi hj).eqTrans (right_map_cell _ _ m b m i j hi hj).eqSymm

#print axioms weighted_pairing
#print axioms weighted_self

end LeanProofs.IPRA.Analysis.RationalWeightedPairing
