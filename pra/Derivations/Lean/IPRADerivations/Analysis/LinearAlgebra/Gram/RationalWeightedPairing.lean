import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorGram

/-! # Rectangular weighted pairings over the rationals

Right multiplication by a diagonal metric scales each column of the
transpose. Its Gaussian embedding therefore acts as the weighted adjoint,
including when some weights vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalWeightedPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedGram (weightedAdjoint weightedGram)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorGram (crossGram)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowIndependence (transpose)
open GaussianRightMapCode (right_map_congr right_map_rectangular)
open RationalGaussianEmbedding (embed)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalGramFrame (cell_of_matrix_eq matrix_transpose_adjoint)
open RationalGramDiagonal (metric weighted_adjoint_metric)
open RationalMatrixAlgebra (matMul matrix_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_left_code (w : PTm 2) (X b m x : PTm n) :
    Γ ⊢[PRAAx] matrix (matMul (transpose X b m) (metric w b x) m b b) m b ≐
      weightedAdjoint w (matrix X b m) b m x :=
  (matrix_matMul _ _ m b b).eqTrans
    ((right_map_congr m b b (matrix_transpose_adjoint X b m) (.eqRefl _)).eqTrans
      (weighted_adjoint_metric w (matrix X b m) b m x).eqSymm)

/-- Embed the pairing once for arbitrary left and right column families. -/
theorem weighted_product (w : PTm 2) (X Y b m x : PTm n) :
    Γ ⊢[PRAAx] matrix (matMul (matMul (transpose X b m) (metric w b x) m b b) Y m b m) m m ≐
      rightMap (weightedAdjoint w (matrix X b m) b m x) (matrix Y b m) m b m :=
  (matrix_matMul _ Y m b m).eqTrans
    (right_map_congr m b m (weighted_left_code w X b m x) (.eqRefl _))

theorem weighted_left (w : PTm 2) (X b m x i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] cell (matrix (matMul (transpose X b m) (metric w b x) m b b) m b) i k ≐
      cell (weightedAdjoint w (matrix X b m) b m x) i k :=
  (matrix_lookup _ _ _ _ _ hi hk).eqTrans (cell_of_matrix_eq (weighted_left_code w X b m x) hi hk)

theorem weighted_pairing (w : PTm 2) (X Y b m x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (matMul (matMul (transpose X b m) (metric w b x) m b b) Y m b m) i j) ≐
      cell (crossGram w (matrix X b m) (matrix Y b m) b m x) i j :=
  cell_of_matrix_eq ((weighted_product w X Y b m x).eqTrans
    (right_map_rectangular _ _ b m)) hi hj

theorem weighted_self (w : PTm 2) (X b m x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell (matMul (matMul (transpose X b m) (metric w b x) m b b) X m b m) i j) ≐
      cell (weightedGram w (matrix X b m) b m x) i j :=
  cell_of_matrix_eq (weighted_product w X X b m x) hi hj

#print axioms weighted_left_code
#print axioms weighted_product
#print axioms weighted_pairing
#print axioms weighted_self

end LeanProofs.IPRA.Analysis.RationalWeightedPairing
