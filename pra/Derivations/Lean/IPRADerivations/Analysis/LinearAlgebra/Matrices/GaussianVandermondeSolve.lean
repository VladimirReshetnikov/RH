import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianFiberDeterminantNonzero
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRightInverse
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianConstantProduct
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalPoint
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Solving the integer Vandermonde system

The columns are the powers of 0 through H−1. Transposing the full-rank
evaluation table gives a computed right inverse. Multiplication by this
inverse works for any number of right-hand sides, including empty tables. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianVandermondeSolve

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianConstantProduct (natural_power)
open GaussianFiberDeterminantNonzero (determinant_nonzero)
open GaussianIntegerCell (isIntCell_natural isIntCell_congr)
open GaussianIntegerCells (integerCells integerRow)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (W W_lookup W_shape weight_upper)
open GaussianRationalFiniteRoots (distinct distinctFrom)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_difference
  natural_point_ne_zero)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalTransposeRightInverse (transposeRightInverse transpose_right_inverse_cell)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open GaussianTranslatedNonconstant (recode)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId canonicalCells rightMap_canonical
  rightMap_id_left_at rightMap_id_left)
open SpreadMatrixTrace (same row read assoc chain flip post right_map_code)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H b e i j Y : PTm n}

def nodes (H : PTm n) := sequence (naturalPoint (var 0)) H zero
def matrix (H : PTm n) := transpose (W (nodes H) H) H H
def inverse (H : PTm n) := transposeRightInverse (W (nodes H) H) H
def solution (Y H b : PTm n) := rightMap (inverse H) Y H H b

ipra_subst nodes
ipra_subst matrix
ipra_subst inverse
ipra_subst solution

theorem nodes_length (H : PTm n) : Γ ⊢[PRAAx] length (nodes H) ≐ H :=
  sequence_length _ _ _

theorem nodes_at (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] entry (nodes H) j ≐ naturalPoint j := by
  ipra_seq hj [subst_naturalPoint]

theorem nodes_distinct (H : PTm n) : Γ ⊢[PRAAx] distinct (nodes H) := by
  unfold distinct distinctFrom
  ipra_enter [hi,hj,hij] using [subst_length,subst_nodes,subst_qsub,subst_entry]
  have eq := (qsub_congr (nodes_at (lt_congr (.eqRefl _) (nodes_length _) hj))
    (nodes_at (lt_congr (.eqRefl _) (nodes_length _) hi))).eqTrans
      (natural_point_difference (eq_add_of_le (le_of_lt hij)))
  exact .impI ((natural_point_ne_zero (Common.one_le_monus_of_lt _ _ hij)).wk.impE
    (eq.wk.eqSymm.eqTrans Prf.hyp0))

theorem matrix_at (he : Γ ⊢[PRAAx] lt e H) (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] cell (matrix H) e j ≐ power (naturalPoint j) e := by
  refine (transpose_lookup _ _ _ _ _ he hj).eqTrans ((W_lookup _ _ _ _ hj he).eqTrans
    ((weight_upper _ _ _ (lt_congr (.eqRefl _) (nodes_length H).eqSymm hj)).eqTrans ?_))
  ipra_rw [nodes_at hj] using [subst_power]

theorem matrix_natural (he : Γ ⊢[PRAAx] lt e H) (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] cell (matrix H) e j ≐ naturalPoint (pw j e) :=
  (matrix_at he hj).eqTrans (natural_power j e)

theorem matrix_integer (H : PTm n) : Γ ⊢[PRAAx] integerCells (matrix H) H := by
  unfold integerCells integerRow
  ipra_enter [he,hj] using [subst_matrix]
  exact isIntCell_congr (matrix_natural he hj).eqSymm (isIntCell_natural _)

/-- A right inverse for the transpose of any completed evaluation table. -/
theorem inverse_of_distinct {Z : PTm n} (hd : Γ ⊢[PRAAx] distinct Z)
    (hs : Γ ⊢[PRAAx] le (length Z) H) :
    Γ ⊢[PRAAx] same (rightMap (transpose (W Z H) H H)
      (transposeRightInverse (W Z H) H) H H H) (matId H) H H := by
  have hr := full_rank_of_nonzero _ _ (W_shape Z H) (determinant_nonzero Z H hd hs)
  unfold same row
  ipra_enter [hi,hj] with [hr]
  exact (transpose_right_inverse_cell _ _ _ _ (W_shape _ _) hr hi hj).eqTrans
    (matId_at _ _ _ hi hj).eqSymm

theorem right_inverse (H : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matrix H) (inverse H) H H H) (matId H) H H :=
  inverse_of_distinct (nodes_distinct H) (le_congr (nodes_length H).eqSymm (.eqRefl _) (le_refl _))

theorem solve_normalized (Y H b : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matrix H) (solution Y H b) H H b)
      (rightMap (matId H) Y H H b) H b :=
  chain (flip (assoc (matrix H) (inverse H) Y H H H b)) (post Y b (right_inverse H))

/-- On raw inputs the product returns the canonical code of each requested value. -/
theorem solve_at (Y : PTm n) (hi : Γ ⊢[PRAAx] lt i H) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] cell (rightMap (matrix H) (solution Y H b) H H b) i j ≐ recode (cell Y i j) :=
  (read (solve_normalized _ _ _) hi hj).eqTrans (rightMap_id_left_at _ _ _ _ _ hi hj)

theorem solve (hy : Γ ⊢[PRAAx] canonicalCells Y H b) :
    Γ ⊢[PRAAx] same (rightMap (matrix H) (solution Y H b) H H b) Y H b :=
  chain (solve_normalized _ _ _) (rightMap_id_left _ _ _ hy)

/-- For a product as right-hand side, the entire reconstructed table code agrees. -/
theorem solve_product (U V H L b : PTm n) :
    Γ ⊢[PRAAx] rightMap (matrix H) (solution (rightMap U V H L b) H b) H H b ≐
      rightMap U V H L b :=
  right_map_code (solve (rightMap_canonical U V H L b))

#print axioms nodes_length
#print axioms nodes_at
#print axioms nodes_distinct
#print axioms matrix_at
#print axioms matrix_natural
#print axioms matrix_integer
#print axioms inverse_of_distinct
#print axioms right_inverse
#print axioms solve_normalized
#print axioms solve_at
#print axioms solve
#print axioms solve_product

end LeanProofs.IPRA.Analysis.GaussianVandermondeSolve
