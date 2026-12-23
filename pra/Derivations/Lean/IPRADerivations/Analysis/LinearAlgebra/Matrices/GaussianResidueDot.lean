import IPRADerivations.Algebra.FiniteSeries.PowerCombination
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegralResidue
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-! # Residue readings of Gaussian dot products

Read the entries along a row and a column by arbitrary natural programs.
A sum of their products represents the corresponding entry of the rectangular
matrix product. The natural summand may list the column factor first. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.Analysis.GaussianResidueDot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open SpreadNeighborIntegral (integer)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborIntegralResidue (holds subst_holds total multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem holds_rem_eq {X q u v : PTm n} (h : Γ ⊢[PRAAx] holds X q u)
    (g : Γ ⊢[PRAAx] holds X q v) : Γ ⊢[PRAAx] rem u q ≐ rem v q :=
  h.andE₂.eqSymm.eqTrans g.andE₂

def matrixResidueRow : PTm 2 :=
  let x := sndT (var 1)
  residue (cell (fstT x) (sndT x) (var 0)) (fstT (var 1))

def matrixResidueColumn : PTm 2 :=
  let x := sndT (var 1)
  residue (cell (fstT x) (var 0) (sndT x)) (fstT (var 1))

theorem matrix_residue_row_at (q A i b : PTm n) :
    Γ ⊢[PRAAx] inst2 matrixResidueRow b (pairT q (pairT A i)) ≐ residue (cell A i b) q := by
  ipra_eval [matrixResidueRow,subst_residue,subst_cell]

theorem matrix_residue_column_at (q B j b : PTm n) :
    Γ ⊢[PRAAx] inst2 matrixResidueColumn b (pairT q (pairT B j)) ≐ residue (cell B b j) q := by
  ipra_eval [matrixResidueColumn,subst_residue,subst_cell]

theorem holds_matrix_residue_row (q A i b : PTm n) (h : Γ ⊢[PRAAx] integer (cell A i b)) :
    Γ ⊢[PRAAx] holds (cell A i b) q (inst2 matrixResidueRow b (pairT q (pairT A i))) :=
  .andI h (congrAp2 remF (matrix_residue_row_at q A i b).eqSymm (.eqRefl _))

theorem holds_matrix_residue_column (q B j b : PTm n) (h : Γ ⊢[PRAAx] integer (cell B b j)) :
    Γ ⊢[PRAAx] holds (cell B b j) q (inst2 matrixResidueColumn b (pairT q (pairT B j))) :=
  .andI h (congrAp2 remF (matrix_residue_column_at q B j b).eqSymm (.eqRefl _))

theorem holds_scalar_dot (f g t : PTm 2) (A B k i j q x y z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      holds (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift q) (inst2 f (var 0) (Syn.shift x))))
    (col : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      holds (cell (Syn.shift B) (var 0) (Syn.shift j)) (Syn.shift q) (inst2 g (var 0) (Syn.shift y))))
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 t (var 0) (Syn.shift z) ≐ inst2 g (var 0) (Syn.shift y) * inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] holds (scalarDot A B k i j) q (ap2 (sumF t) k z) := by
  refine total scalarBody t k _ z q hq ?_
  ipra_enter [hb] with [hq] using [subst_scalarData]
  ipra_rw [scalar_body_at,terms.allOpen.wk.impE hb,mul_comm] using [subst_holds]
  exact multiply hq (row.allOpen.wk.impE hb) (col.allOpen.wk.impE hb)

theorem holds_right_map_cell (f g t : PTm 2) (A B m k N i j q x y z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j N)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      holds (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift q) (inst2 f (var 0) (Syn.shift x))))
    (col : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      holds (cell (Syn.shift B) (var 0) (Syn.shift j)) (Syn.shift q) (inst2 g (var 0) (Syn.shift y))))
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 t (var 0) (Syn.shift z) ≐ inst2 g (var 0) (Syn.shift y) * inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] holds (cell (rightMap A B m k N) i j) q (ap2 (sumF t) k z) := by
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hi hj] using [subst_holds]
  exact holds_scalar_dot f g t A B k i j q x y z hq row col terms

open LeanProofs.IPRA.Algebra.FiniteSeries

/-- Read a dot product whose left entry at position b uses column b
of f at row i. The physical row a may differ from i, for example when
a matrix stores its coefficients in reverse order. -/
theorem holds_column_sum (f r : PTm 2) (A B k a j q i x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      holds (cell (Syn.shift A) (Syn.shift a) (var 0)) (Syn.shift q)
        (inst2 f (Syn.shift i) (pairT (var 0) (Syn.shift x)))))
    (col : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      holds (cell (Syn.shift B) (var 0) (Syn.shift j)) (Syn.shift q)
        (inst2 r (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] holds (scalarDot A B k a j) q
      (inst2 (columnSum f r) i (pairT k (pairT x y))) := by
  ipra_rw [column_sum_at] using [subst_holds]
  refine holds_scalar_dot (transposeBody f) r (transposeBody (weightedCell f r))
    A B k a j q (pairT i x) y (pairT i (pairT x y)) hq ?_ col ?_
  · ipra_enter [hb] using [subst_pairT]
    ipra_rw [transpose_at] using [subst_holds]
    exact row.allOpen.wk.impE hb
  · ipra_enter [_hb] using [subst_pairT]
    exact (column_term_at _ _ _ _ _ _).eqTrans
      (congrMul (.eqRefl _) (transpose_at _ _ _ _).eqSymm)

#print axioms holds_column_sum
#print axioms holds_rem_eq
#print axioms holds_matrix_residue_row
#print axioms holds_matrix_residue_column
#print axioms holds_scalar_dot
#print axioms holds_right_map_cell

end LeanProofs.IPRA.Analysis.GaussianResidueDot
