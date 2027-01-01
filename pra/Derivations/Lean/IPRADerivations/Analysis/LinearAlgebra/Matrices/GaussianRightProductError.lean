import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramVariation
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnError
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScalarDotReverse

/-! # Entry errors under rectangular right multiplication

After transposition, each row is a column acted on by the transpose
of the common right factor. This uses the same precision as the
column estimate and requires no bounds on the varying factor. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMatrixFiniteSums (scalar_dot_transpose)
open GaussianRationalMetric (subst_distanceBounded)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open SpreadMatrixTrace (same subst_same read)
open TerminalRowGramVariation (entriesClose subst_entriesClose entry_close_at rowClose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X Y r k s i j C D : PTm n}

theorem close_transpose_row (h : Γ ⊢[PRAAx] entriesClose A X r k C D)
    (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] close (transpose A r k) (transpose X r k) k i i C D := by
  unfold close
  ipra_enter [hj] with [h,hi] using [subst_entriesClose,subst_distanceBounded,subst_cell,subst_transpose]
  exact distance_congr (transpose_lookup _ _ _ _ _ hj hi).eqSymm
    (transpose_lookup _ _ _ _ _ hj hi).eqSymm (.eqRefl _) (.eqRefl _)
    (entry_close_at _ _ _ _ _ _ _ _ h hi hj)

private theorem product_transpose_at (A B k : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (rightMap A B r k s) i j ≐
      cell (rightMap (transpose B k s) (transpose A r k) s k r) j i :=
  ipra_chain [right_map_cell _ _ _ _ _ _ _ hi hj, scalar_dot_transpose _ _ _ _ _ _ _ hi hj,
    ← right_map_cell _ _ _ _ _ _ _ hj hi]

theorem right_product_close (B : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] entriesClose A X r k one (productPrecision (transpose B k s) s k D)) :
    Γ ⊢[PRAAx] entriesClose (rightMap A B r k s) (rightMap X B r k s) r s one D := by
  unfold entriesClose rowClose
  ipra_enter [hi,hj] with [hd,h] using [subst_entriesClose,subst_distanceBounded,subst_cell,
    subst_rightMap,subst_productPrecision,subst_transpose,one]
  have p := product_close _ _ hi hi hd (close_transpose_row h hi)
  exact distance_congr (product_transpose_at _ _ _ hi hj).eqSymm
    (product_transpose_at _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) (close_at p hj)

theorem entriesClose_of_same_left (h : Γ ⊢[PRAAx] entriesClose A X r s C D)
    (ext : Γ ⊢[PRAAx] same Y A r s) :
    Γ ⊢[PRAAx] entriesClose Y X r s C D := by
  unfold entriesClose rowClose
  ipra_enter [hi,hj] with [h,ext] using [subst_entriesClose,subst_same,subst_distanceBounded,subst_cell]
  exact distance_congr (read ext hi hj).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (entry_close_at _ _ _ _ _ _ _ _ h hi hj)

theorem right_product_close_ext (B : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] entriesClose A X r k one (productPrecision (transpose B k s) s k D))
    (ext : Γ ⊢[PRAAx] same Y (rightMap A B r k s) r s) :
    Γ ⊢[PRAAx] entriesClose Y (rightMap X B r k s) r s one D :=
  entriesClose_of_same_left (right_product_close B hd h) ext

#print axioms close_transpose_row
#print axioms right_product_close
#print axioms entriesClose_of_same_left
#print axioms right_product_close_ext

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual
