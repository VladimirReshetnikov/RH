import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics

/-! The trace of a product of two stored Gaussian rational square
matrices is invariant under exchange of the factors. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.Analysis.GaussianRationalMatrixTrace

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (row column rowFirst columnFirst)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct scalarDot scalarData subst_scalarData product_lookup scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianScalarTriangularDeterminant (diagonalBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def trace (A m : PTm n) := sum diagonalBody m A
ipra_subst trace

private def products : PTm 3 :=
  qmul (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 1) (var 0))

private theorem term_at (A B i j : PTm n) :
    Γ ⊢[PRAAx] inst3 products i j (pairT A B) ≐ qmul (cell A i j) (cell B j i) := by
  simp only [products,inst3,subst_qmul,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (qmul (cell (var 0) (var 2) (var 3)) (cell (var 1) (var 3) (var 2)) : PTm 4)
    with [fst_pair A B,snd_pair A B,.eqRefl i,.eqRefl j] using [subst_qmul,subst_cell]

private theorem row_dot (A B m i : PTm n) :
    Γ ⊢[PRAAx] scalarDot A B m i i ≐ row products i m (pairT A B) := by
  ipra_qsum_congr [_hj] using [scalarDot,row,subst_scalarData]
  ipra_scope j sh Δ
  exact (scalar_body_at (sh A) (sh B) (sh i) (sh i) j).eqTrans (term_at (sh A) (sh B) (sh i) j).eqSymm

private theorem column_dot (A B m j : PTm n) :
    Γ ⊢[PRAAx] scalarDot B A m j j ≐ column products j m (pairT A B) := by
  ipra_qsum_congr [_hi] using [scalarDot,column,subst_scalarData]
  ipra_scope i sh Δ
  exact (scalar_body_at (sh B) (sh A) (sh j) (sh j) i).eqTrans
    ((qmul_commutative _ _).eqTrans (term_at (sh A) (sh B) i (sh j)).eqSymm)

/-- Exact cyclicity of the literal finite matrix trace. -/
theorem trace_cyclic (A B m : PTm n) :
    Γ ⊢[PRAAx] trace (matrixProduct A B m) m ≐ trace (matrixProduct B A m) m := by
  have rows : Γ ⊢[PRAAx] trace (matrixProduct A B m) m ≐ rowFirst products m m (pairT A B) := by
    ipra_qsum_congr [hi] using [trace,rowFirst,subst_matrixProduct]
    ipra_scope i sh Δ
    exact (product_lookup (sh A) (sh B) (sh m) i i hi hi).eqTrans (row_dot (sh A) (sh B) (sh m) i)
  have cols : Γ ⊢[PRAAx] trace (matrixProduct B A m) m ≐ columnFirst products m m (pairT A B) := by
    ipra_qsum_congr [hj] using [trace,columnFirst,subst_matrixProduct]
    ipra_scope j sh Δ
    exact (product_lookup (sh B) (sh A) (sh m) j j hj hj).eqTrans (column_dot (sh A) (sh B) (sh m) j)
  exact rows.eqTrans ((GaussianRationalFubini.fubini products m m (pairT A B)).eqTrans cols.eqSymm)

#print axioms trace_cyclic

end LeanProofs.IPRA.Analysis.GaussianRationalMatrixTrace
