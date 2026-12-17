import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealPivotRows
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianFixedAxis

/-! Read a Gaussian table fixed by conjugation as a rational table.
The embedding recovers each original cell exactly, even when the
rectangular table has no prescribed outer sequence code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRealPivotRows
  (realMatrix subst_realMatrix real_matrix_at)
open private realRow from IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealPivotRows
open GaussianRationalConjugation (point_congr point_embed subst_point)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open GaussianEulerDecayRealSamples (fixed_axis_embedding)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalRightInverseRank (identityCells)
open GaussianRationalRightMapRank (rightMap)
open RationalGaussianEmbedding (embed_congr subst_embed)
open RationalFullRankSolver (fullColumns full_of_left_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {T U m k i j : PTm n}

private def realBody : PTm 3 := fstT (cell (var 2) (var 0) (var 1))

def project (T m k : PTm n) := table realBody m k T

ipra_subst project

theorem project_at (T : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (project T m k) i j ≐ fstT (cell T i j) := by
  simpa only [project,realBody,subst_fstT,subst_cell,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup realBody m k T i j hi hj

theorem matrix_real (A m k : PTm n) : Γ ⊢[PRAAx] realMatrix (matrix A m k) m k := by
  unfold realMatrix realRow
  ipra_enter [hi,hj] using [subst_point,subst_cell,subst_matrix]
  ipra_scope [i,j] sh Δ shifting [A,m,k]
  have e := matrix_lookup A' m' k' i j hi hj
  exact (point_congr e).eqTrans ((point_embed _).eqTrans e.eqSymm)

theorem embed_project (h : Γ ⊢[PRAAx] realMatrix T m k) :
    Γ ⊢[PRAAx] embeds (project T m k) T m k := by
  unfold embeds embedRow
  ipra_enter [hi,hj] with [h] using [subst_realMatrix,subst_project,subst_embed,subst_cell]
  exact (embed_congr (project_at _ hi hj)).eqTrans (fixed_axis_embedding _ (real_matrix_at _ _ _ _ _ h hi hj))

theorem project_full (ht : Γ ⊢[PRAAx] realMatrix T m k) (hu : Γ ⊢[PRAAx] realMatrix U k m)
    (h : Γ ⊢[PRAAx] identityCells (rightMap U T k m k) k) :
    Γ ⊢[PRAAx] fullColumns (project T m k) m k :=
  full_of_left_inverse (right_inverse (embed_project hu) (embed_project ht) h)

#print axioms embed_project
#print axioms project_full

end LeanProofs.IPRA.Analysis.RationalGaussianProduct
