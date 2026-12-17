import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixGrid
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageSection
import IPRADerivations.Core.LogicTactics

/-! Recover a rational substitution from tests at the integer grid.
Each test can have its own Gaussian witness. A section of the
original matrix converts these separate witnesses into a single
rational coefficient matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.RationalColumnEvaluation

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalGaussianEmbedding (embed_equal)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianPowerColumn (powerColumn subst_powerColumn)
open RationalMatrixGrid (gridEq gridEqRow matEq_of_grid)

def belongs (B X m s : PTm n) :=
  Fm.ex (agrees (Syn.shift X) (evaluate (Syn.shift B) (var 0) (Syn.shift m) (Syn.shift s)) (Syn.shift m))

def gridImage (A B m N s : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift N)) ⟶
    belongs (Syn.shift B)
      (evaluate (Syn.shift A) (powerColumn (gridPoint (var 0)) (succ (Syn.shift N)))
        (Syn.shift m) (succ (Syn.shift N))) (Syn.shift m) (Syn.shift s))

ipra_subst belongs [Syn.shift_subst,Syn.subst_shift,subst_agrees,subst_evaluate]
ipra_subst gridImage [Syn.shift_subst,Syn.subst_shift,subst_belongs,subst_evaluate,
  subst_powerColumn,subst_gridPoint]

variable {P A B X Y m r s N i t : PTm n}

theorem belongs_of_agrees (h : Γ ⊢[PRAAx] agrees X (evaluate B Y m s) m) :
    Γ ⊢[PRAAx] belongs B X m s := by
  refine .exI Y ?_
  simpa only [subst_agrees,subst_evaluate,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h

theorem belongs_fixed (h : Γ ⊢[PRAAx] matEq (matMul P B m m s) B m s)
    (u : Γ ⊢[PRAAx] belongs B (evaluate A X m r) m s) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (evaluate (matMul P A m m r) X m r) i zero ≐
      cell (evaluate A X m r) i zero := by
  unfold belongs at u
  ipra_obtain e := u with [h,hi] using [subst_matEq,subst_matMul,subst_cell,subst_evaluate,subst_agrees]
  exact fixed_at h e hi

theorem grid_image_at (h : Γ ⊢[PRAAx] gridImage A B m N s) (ht : Γ ⊢[PRAAx] lt t (succ N)) :
    Γ ⊢[PRAAx] belongs B (evaluate A (powerColumn (gridPoint t) (succ N)) m (succ N)) m s := by
  ipra_elim h at t with [ht] using [gridImage,subst_belongs,subst_evaluate,subst_powerColumn,subst_gridPoint]

theorem grid_fixed (h : Γ ⊢[PRAAx] matEq (matMul P B m m s) B m s)
    (u : Γ ⊢[PRAAx] gridImage A B m N s) :
    Γ ⊢[PRAAx] matEq (matMul P A m m (succ N)) A m (succ N) := by
  apply matEq_of_grid
  unfold gridEq gridEqRow
  ipra_enter [hi,ht] with [h,u] using [subst_matEq,subst_matMul,subst_gridImage,
    subst_scalarDot,subst_matrix,subst_gridPoint,subst_powerColumn]
  exact (evaluate_at _ _ _ hi).eqSymm.eqTrans
    ((belongs_fixed h (grid_image_at u ht) hi).eqTrans (evaluate_at _ _ _ hi))

/-- A section G and separate grid tests for E give a substitution G E B. -/
theorem grid_substitution {E G : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul (matMul B G m (succ N) m) B m m (succ N)) B m (succ N))
    (u : Γ ⊢[PRAAx] gridImage (matMul E B m m (succ N)) B m N (succ N)) :
    let T := matMul E B m m (succ N)
    Γ ⊢[PRAAx] matEq T (matMul B (matMul G T (succ N) m (succ N)) m (succ N) (succ N)) m (succ N) :=
  RationalImageSection.substitution_of_fixed (grid_fixed h u)

#print axioms grid_fixed
#print axioms grid_substitution

end LeanProofs.IPRA.Analysis.RationalColumnEvaluation
