import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrbitLeading

/-! # A unit entry in the complementary factor of a cyclic difference -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat_at matAdd matAdd_congr_matEq matMul_zero_right)
open RationalCyclicAction (orbitSum subst_orbitSum
  primitive_zero primitive_succ orbit_stride)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixValuation (orbitFactor subst_orbitFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U h s t j m p A B x : PTm n}

theorem factor_step (U h s j : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitFactor U h s (succ j))
      (matAdd (orbitFactor U h s j) (orbitSum U h (j*s)) h h) h h := by
  unfold orbitFactor
  ipra_rw [primitive_succ] using [subst_matEq,subst_matMul]
  exact matEq_trans (matMul_add_right _ _ _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (orbit_stride _ _ _ _))

theorem factor_below (cols : Γ ⊢[PRAAx] cyclicColumns U h) (ht : Γ ⊢[PRAAx] lt t h)
    (hs : Γ ⊢[PRAAx] le one s) (size : Γ ⊢[PRAAx] m*s ≐ succ t) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitFactor U h s m) t zero) scalarZero := by
  ipra_binduct_upto m using [subst_rationalEq,subst_cell,subst_orbitFactor,subst_scalarZero]
  · unfold orbitFactor
    ipra_rw [primitive_zero] using [subst_rationalEq,subst_cell,subst_matMul]
    have hz := lt_of_le_of_lt (zero_le _) ht
    exact rationalEq_trans (matEq_at (matMul_zero_right _ _ _ _) ht hz)
      (rationalEq_of_eq (zeroMat_at _ _ _ _ ht hz))
  · ipra_step [ih,hi] with [cols,ht,hs,size] using [subst_cyclicColumns,subst_rationalEq,
      subst_cell,subst_orbitFactor,subst_scalarZero]
    have low := Order.le_of_lt_succ (lt_congr (.eqRefl _) size (Order.mul_lt_mul_right hs hi))
    exact rationalEq_trans (matEq_at (factor_step _ _ _ _) ht (lt_of_le_of_lt (zero_le _) ht))
      (leading_add ht ih (orbit_below cols ht low))

theorem factor_unit (cols : Γ ⊢[PRAAx] cyclicColumns U h) (hs : Γ ⊢[PRAAx] le one s)
    (dim : Γ ⊢[PRAAx] h ≐ m*s) (last : Γ ⊢[PRAAx] h ≐ succ t)
    (size : Γ ⊢[PRAAx] p ≐ succ m) :
    Γ ⊢[PRAAx] rationalEq (cell (orbitFactor U h s p) t zero) scalarOne := by
  have ht : Γ ⊢[PRAAx] lt t h := le_congr (.eqRefl _) last.eqSymm (le_refl _)
  have endpt := dim.eqSymm.eqTrans last
  ipra_rw [size] using [subst_rationalEq,subst_cell,subst_orbitFactor]
  refine rationalEq_trans (matEq_at (factor_step _ _ _ _) ht (lt_of_le_of_lt (zero_le _) ht))
    (leading_add ht (factor_below cols ht hs endpt) ?_)
  ipra_rw [endpt] using [subst_rationalEq,subst_cell,subst_orbitSum]
  exact orbit_leading cols ht

#print axioms factor_step
#print axioms factor_unit

end LeanProofs.IPRA.Analysis.RationalMetricGraph
