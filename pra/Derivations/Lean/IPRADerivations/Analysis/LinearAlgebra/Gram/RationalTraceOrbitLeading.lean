import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicStride
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrbitProjection

/-! # Read the leading coefficient of a cyclic orbit sum -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at matAdd matAdd_at matMul_zero_right)
open RationalCyclicAction (power subst_power orbitSum subst_orbitSum orbit_zero orbit_succ
  primitive_zero primitive_succ orbit_stride)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_recode add_zero_left
  add_rationalEq_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixValuation (orbitFactor subst_orbitFactor)
open RationalStarAlgebraTraceForm (matMul_stdCol colOfMat_at stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U h s t j m p A B x : PTm n}

theorem leading_add (ht : Γ ⊢[PRAAx] lt t h)
    (a : Γ ⊢[PRAAx] rationalEq (cell A t zero) scalarZero)
    (b : Γ ⊢[PRAAx] rationalEq (cell B t zero) x) :
    Γ ⊢[PRAAx] rationalEq (cell (matAdd A B h h) t zero) x :=
  rationalEq_trans (rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ ht (lt_of_le_of_lt (zero_le _) ht)).eqTrans
    ((add_rationalEq_congr a b).eqTrans (add_zero_left _)))) (rationalEq_recode _)

theorem column_power (cols : Γ ⊢[PRAAx] cyclicColumns U h) (ht : Γ ⊢[PRAAx] lt t h)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (power U h j) t zero)
      (cell (RationalStarAlgebraTraceForm.stdCol h j) t zero) := by
  have hz := lt_of_le_of_lt (zero_le _) ht
  have e := matEq_trans (matEq_symm (matMul_stdCol _ _ _ _ hz)) (cyclic_at cols hj)
  exact rationalEq_trans (rationalEq_of_eq (colOfMat_at _ _ _ _ ht).eqSymm)
    (matEq_at e ht (le_refl one))

theorem orbit_below (cols : Γ ⊢[PRAAx] cyclicColumns U h) (ht : Γ ⊢[PRAAx] lt t h)
    (hj : Γ ⊢[PRAAx] le j t) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitSum U h j) t zero) scalarZero := by
  ipra_binduct_upto j using [subst_rationalEq,subst_cell,subst_orbitSum,subst_scalarZero]
  · ipra_rw [orbit_zero] using [subst_rationalEq,subst_cell]
    exact rationalEq_of_eq (zeroMat_at _ _ _ _ ht (lt_of_le_of_lt (zero_le _) ht))
  · ipra_step [ih,hi] with [cols,ht,hj] using [subst_cyclicColumns,subst_rationalEq,
      subst_cell,subst_orbitSum,subst_scalarZero]
    have low := le_trans hi hj
    have below := lt_of_le_of_lt (le_of_lt low) ht
    ipra_rw [orbit_succ] using [subst_rationalEq,subst_cell]
    refine leading_add ht ih (rationalEq_trans (column_power cols ht below)
      (rationalEq_of_eq (stdCol_off _ _ _ ht below ?_)))
    exact .impI ((Common.ne_of_lt low.wk).impE Prf.hyp0.eqSymm)

theorem orbit_leading (cols : Γ ⊢[PRAAx] cyclicColumns U h) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitSum U h (succ t)) t zero) scalarOne := by
  ipra_rw [orbit_succ] using [subst_rationalEq,subst_cell]
  exact leading_add ht (orbit_below cols ht (le_refl t))
    (rationalEq_trans (column_power cols ht ht) (rationalEq_of_eq (stdCol_diag _ _ _ ht ht (.eqRefl _))))

#print axioms orbit_below
#print axioms orbit_leading

end LeanProofs.IPRA.Analysis.RationalMetricGraph
