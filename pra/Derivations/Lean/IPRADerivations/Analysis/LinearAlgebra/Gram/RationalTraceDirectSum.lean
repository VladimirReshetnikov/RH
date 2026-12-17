import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Repeated metrics and trace forms commute with direct sums -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_mul)
open RationalBlockTriangular (matEq_blockDiagMat)
open RationalDivision (rationalEq_of_eq)
open RationalLocalJacobi (blockDiagMat_assoc matEq_dim_congr)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem leading_diagonal (A B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat A B p q) A p p := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_blockDiagMat,subst_cell,subst_rationalEq]
  exact rationalEq_of_eq (blockDiagMat_tl _ _ _ _ _ _ hi hj)

private theorem append_step (T u v h : PTm n)
    (ih : Γ ⊢[PRAAx] matEq (blockMetric T (u+v) h)
      (blockDiagMat (blockMetric T u h) (blockMetric T v h) (u*h) (v*h)) (u*h+v*h) (u*h+v*h)) :
    Γ ⊢[PRAAx] matEq (blockMetric T (u+succ v) h)
      (blockDiagMat (blockMetric T u h) (blockMetric T (succ v) h) (u*h) (succ v*h))
      (u*h+succ v*h) (u*h+succ v*h) := by
  have dims : Γ ⊢[PRAAx] (v+one)*h ≐ v*h+h := by ipra_ring
  have both : Γ ⊢[PRAAx] (u+v)*h ≐ u*h+v*h := by ipra_ring
  have last := trace_split (Γ := Γ) T (u+v) h
  ipra_rw [both] at last using [subst_matEq,subst_blockDiagMat,subst_blockMetric]
  ipra_rw [succ_eq_add_one v,← add_assoc u v one,dims] using
    [subst_matEq,subst_blockMetric,subst_blockDiagMat]
  have assoc := add_assoc (Γ := Γ) (u*h) (v*h) h
  have parts := matEq_trans last (matEq_blockDiagMat ih (matEq_refl T h h))
  refine matEq_trans (matEq_dim_congr assoc assoc (matEq_trans parts
    (blockDiagMat_assoc _ _ _ _ _ _))) ?_
  exact matEq_blockDiagMat (matEq_refl _ _ _) (matEq_symm (trace_split T v h))

theorem trace_append (T u v h : PTm n) :
    Γ ⊢[PRAAx] matEq (blockMetric T (u+v) h)
      (blockDiagMat (blockMetric T u h) (blockMetric T v h) (u*h) (v*h)) (u*h+v*h) (u*h+v*h) := by
  ipra_binduct v using [subst_matEq,subst_blockMetric,subst_blockDiagMat]
  · ipra_rw [add_zero u,zero_mul h,add_zero (u*h)] using
      [subst_matEq,subst_blockMetric,subst_blockDiagMat]
    exact matEq_symm (leading_diagonal _ _ _ _)
  · ipra_step [ih] using [subst_matEq,subst_blockMetric,subst_blockDiagMat]
    exact append_step _ _ _ _ ih

theorem trace_direct_sum (T A B u v h : PTm n) :
    Γ ⊢[PRAAx] matEq (traceForm T (blockDiagMat A B (u*h) (v*h)) (u+v) h)
      (blockDiagMat (traceForm T A u h) (traceForm T B v h) (u*h) (v*h)) (u*h+v*h) (u*h+v*h) := by
  have dim : Γ ⊢[PRAAx] (u+v)*h ≐ u*h+v*h := by ipra_ring
  unfold traceForm
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_blockMetric,subst_blockDiagMat]
  exact matEq_trans (matMul_congr_left _ _ _ _ (trace_append T u v h))
    (blockDiagMat_mul _ _ _ _ _ _)

#print axioms trace_append
#print axioms trace_direct_sum

end LeanProofs.IPRA.Analysis.RationalMetricGraph
