import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianProduct

/-! Test a rational matrix against an arbitrary Gaussian column.
Only the zeroth column of the witness is read. Evaluation constructs
a new column, so congruence and composition hold for its whole code. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalColumnEvaluation

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRightMapCode (right_map_congr right_map_compose)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evaluate (A X m s : PTm n) := rightMap (matrix A m s) X m s one
ipra_subst evaluate

def agrees (X Y m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift X) (var 0) zero ≐ cell (Syn.shift Y) (var 0) zero)

ipra_subst agrees [Syn.shift_subst,Syn.subst_shift,subst_cell]

variable {A B X Y m r s i : PTm n}

theorem agrees_at (h : Γ ⊢[PRAAx] agrees X Y m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell X i zero ≐ cell Y i zero := by
  ipra_elim h at i with [hi] using [agrees,subst_cell]

theorem evaluate_at (A X s : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (evaluate A X m s) i zero ≐ scalarDot (matrix A m s) X s i zero :=
  right_map_cell _ _ _ _ _ _ _ hi (Order.lt_succ_of_le (le_refl _))

theorem evaluate_eq (h : Γ ⊢[PRAAx] matEq A B m s) (X : PTm n) :
    Γ ⊢[PRAAx] evaluate A X m s ≐ evaluate B X m s :=
  right_map_congr m s one ((matrix_eq_iff _ _ _ _).iffMpr h) (.eqRefl X)

theorem evaluate_mul_eq (A B X m r s : PTm n) :
    Γ ⊢[PRAAx] evaluate (matMul A B m r s) X m s ≐ evaluate A (evaluate B X r s) m r :=
  (right_map_congr m s one (matrix_matMul A B m r s) (.eqRefl X)).eqTrans
    (right_map_compose (matrix A m r) (matrix B r s) X m r s one)

@[deprecated_arg hi _hi (since := "2026-12-21")]
theorem evaluate_congr (h : Γ ⊢[PRAAx] matEq A B m s) (X : PTm n)
    (_hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (evaluate A X m s) i zero ≐ cell (evaluate B X m s) i zero :=
  cell_congr (evaluate_eq h X) (.eqRefl i) (.eqRefl zero)

@[deprecated_arg hi _hi (since := "2026-12-21")]
theorem evaluate_mul (A B X r s : PTm n) (_hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (evaluate (matMul A B m r s) X m s) i zero ≐
      cell (evaluate A (evaluate B X r s) m r) i zero :=
  cell_congr (evaluate_mul_eq A B X m r s) (.eqRefl i) (.eqRefl zero)

theorem evaluate_agrees (A : PTm n) (h : Γ ⊢[PRAAx] agrees X Y s) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (evaluate A X m s) i zero ≐ cell (evaluate A Y m s) i zero := by
  refine (evaluate_at _ _ _ hi).eqTrans (Prf.eqTrans ?_ (evaluate_at _ _ _ hi).eqSymm)
  refine scalar_dot_congr_cells _ _ _ _ _ _ _ (.allI (.impI (.eqRefl _))) ?_
  ipra_enter [hj] with [h] using [subst_agrees,subst_cell]
  exact agrees_at h hj

/-- A matrix fixing B fixes every test column known to be in its image. -/
theorem fixed_at {P : PTm n} (h : Γ ⊢[PRAAx] matEq (matMul P B m m s) B m s)
    (u : Γ ⊢[PRAAx] agrees (evaluate A X m r) (evaluate B Y m s) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (evaluate (matMul P A m m r) X m r) i zero ≐
      cell (evaluate A X m r) i zero :=
  (evaluate_mul _ _ _ _ _ hi).eqTrans ((evaluate_agrees P u hi).eqTrans
    ((evaluate_mul P B Y _ _ hi).eqSymm.eqTrans ((evaluate_congr h Y hi).eqTrans (agrees_at u hi).eqSymm)))

#print axioms evaluate_eq
#print axioms evaluate_mul_eq
#print axioms fixed_at

end LeanProofs.IPRA.Analysis.RationalColumnEvaluation
