import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRowBuffer
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality

/-! # Recover a rational matrix from its values on power columns

Test a matrix of width N+1 on N+1 grid points. Each output row gives
a polynomial of degree at most N. Equality on the grid recovers its
coefficients as Gaussian values, then the rational embedding reflects
equality of the original matrix entries. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalMatrixGrid

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRowBuffer
  (rowBuffer subst_rowBuffer row_buffer_length row_buffer_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPowerColumn (powerColumn subst_powerColumn power_dot)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (embed embed_canonical rational_equal_of_embed)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m N i j t : PTm n}

def gridEqRow (A B m N i : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift N)) ⟶
    scalarDot (matrix (Syn.shift A) (Syn.shift m) (succ (Syn.shift N)))
      (powerColumn (gridPoint (var 0)) (succ (Syn.shift N)))
      (succ (Syn.shift N)) (Syn.shift i) zero ≐
    scalarDot (matrix (Syn.shift B) (Syn.shift m) (succ (Syn.shift N)))
      (powerColumn (gridPoint (var 0)) (succ (Syn.shift N)))
      (succ (Syn.shift N)) (Syn.shift i) zero)

def gridEq (A B m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    gridEqRow (Syn.shift A) (Syn.shift B) (Syn.shift m) (Syn.shift N) (var 0))

ipra_subst gridEqRow [Syn.subst_shift,Syn.shift_subst,subst_scalarDot,subst_matrix,subst_powerColumn,
  subst_gridPoint]
ipra_subst gridEq [Syn.subst_shift,Syn.shift_subst,subst_gridEqRow]

theorem gridEq_at (h : Γ ⊢[PRAAx] gridEq A B m N) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt t (succ N)) :
    Γ ⊢[PRAAx] scalarDot (matrix A m (succ N)) (powerColumn (gridPoint t) (succ N)) (succ N) i zero ≐
      scalarDot (matrix B m (succ N)) (powerColumn (gridPoint t) (succ N)) (succ N) i zero := by
  have row : Γ ⊢[PRAAx] gridEqRow A B m N i := by
    ipra_elim h at i with [hi] using [gridEq,subst_gridEqRow]
  ipra_elim row at t with [ht] using [gridEqRow,subst_scalarDot,subst_matrix,
    subst_powerColumn,subst_gridPoint]

theorem row_evaluation (C N i z : PTm n) :
    Γ ⊢[PRAAx] scalarDot C (powerColumn z (succ N)) (succ N) i zero ≐
      evaluate (rowBuffer C i N) z := by
  refine power_dot _ _ _ _ _ (row_buffer_length _ _ _) ?_
  ipra_enter [hj] using [subst_rowBuffer,subst_cell,subst_entry]
  exact (row_buffer_at _ _ _ _ (Common.le_of_lt_succ hj)).eqSymm

theorem row_grid (h : Γ ⊢[PRAAx] gridEq A B m N) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] gridEqual (rowBuffer (matrix A m (succ N)) i N)
      (rowBuffer (matrix B m (succ N)) i N) N := by
  ipra_enter [ht] with [h,hi] using [gridEqual,subst_gridEq,subst_rowBuffer,subst_matrix,
    subst_evaluate,subst_gridPoint]
  exact (row_evaluation _ _ _ _).eqSymm.eqTrans
    ((gridEq_at h hi (Order.lt_succ_of_le ht)).eqTrans (row_evaluation _ _ _ _))

theorem coefficient_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (succ N)) :
    Γ ⊢[PRAAx] recode (entry (rowBuffer (matrix A m (succ N)) i N) (monus N j)) ≐
      embed (cell A i j) :=
  (recode_congr ((row_buffer_at _ _ _ _ (Common.le_of_lt_succ hj)).eqTrans
    (matrix_lookup _ _ _ _ _ hi hj))).eqTrans (recode_eq _ (embed_canonical _))

theorem cell_eq_of_grid (h : Γ ⊢[PRAAx] gridEq A B m N) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j (succ N)) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell B i j) := by
  have e := coefficient_recode_equal _ _ _ _ (row_buffer_length _ _ _) (row_buffer_length _ _ _)
    (row_grid h hi) (Common.monus_le_self N j)
  exact rational_equal_of_embed _ _ ((coefficient_at A hi hj).eqSymm.eqTrans
    (e.eqTrans (coefficient_at B hi hj)))

theorem matEq_of_grid (h : Γ ⊢[PRAAx] gridEq A B m N) :
    Γ ⊢[PRAAx] matEq A B m (succ N) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_gridEq,subst_rationalEq,subst_cell]
  exact cell_eq_of_grid h hi hj

#print axioms gridEq_at
#print axioms row_evaluation
#print axioms matEq_of_grid

end LeanProofs.IPRA.Analysis.RationalMatrixGrid
