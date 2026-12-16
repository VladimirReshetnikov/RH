import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteHadamard
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Comparing determinants in a basis diagonalizing the upper form

Hadamard's inequality only needs diagonal bounds after the change of
basis. The determinant factor from the inverse basis is a positive
square and cancels on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalAlgebra (multiply_commutative)
open RationalPrimeValuation (nonzero)
open RationalArithmetic (multiply)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots pivotWeight scaledFactor
  subst_scaledFactor positive_pivots_factor_nonzero)
open RationalGramDiagonal (metric)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_nonzero_det ratInv_mul_right
  pd_factor_matEq pd_metric_isDiag rationalLE_of_rationalEq)
open RationalOrthogonalBasis (matEq_gramMatrix_metricGram
  positive_square_of_nonzero)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor metricGram_id_basis)
open RationalLocalSmith (isDiagMat determinant_diag_eq_prod)
open RationalPositiveDefiniteHadamard (gramDiagonalCaps symmetric_positive_gram_hadamard)
open RationalDeterminantGramMatrix (gramMatrix determinant_gram)
open RationalTriangularDeterminant (diagCellBody)
open private cancel_positive_rationalLE from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D S m : PTm n}

def diagLe (D S m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rationalLE (cell (Syn.shift D) (var 0) (var 0)) (cell (Syn.shift S) (var 0) (var 0)))

def basis (S m : PTm n) := ratInv (scaledFactor S m) m

ipra_subst diagLe [Syn.shift_subst,Syn.subst_shift,subst_cell,subst_rationalLE]
ipra_subst basis [subst_ratInv,subst_scaledFactor]

theorem diagLe_at {i : PTm n} (h : Γ ⊢[PRAAx] diagLe D S m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (cell D i i) (cell S i i) := by
  ipra_elim h at i with [hi] using [diagLe,subst_cell,subst_rationalLE]

private theorem caps {D' S' : PTm n} (hd : Γ ⊢[PRAAx] matEq D D' m m)
    (hs : Γ ⊢[PRAAx] matEq S S' m m) (h : Γ ⊢[PRAAx] diagLe D S m) :
    Γ ⊢[PRAAx] gramDiagonalCaps diagCellBody D' m S' := by
  unfold gramDiagonalCaps
  ipra_enter [hi] with [hd,hs,h] using [subst_matEq,subst_diagLe,subst_cell,subst_rationalLE,subst_inst2]
  have le := rationalLE_of_rationalEq (matEq_at hd hi hi) (matEq_at hs hi hi) (diagLe_at h hi)
  simpa only [diagCellBody,inst2,subst_cell,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using le

theorem diagonalize (ss : Γ ⊢[PRAAx] symmetric S m) (ps : Γ ⊢[PRAAx] positivePivots S m) :
    Γ ⊢[PRAAx] matEq (metricGram S (basis S m) m m) (metric pivotWeight m (pairT S m)) m m := by
  let L := scaledFactor S m
  let Z := metric pivotWeight m (pairT S m)
  have fac : Γ ⊢[PRAAx] matEq S (metricGram Z L m m) m m := pd_factor_matEq S m ss ps
  have inv := ratInv_mul_right L m (positive_pivots_factor_nonzero _ _ ss ps)
  exact matEq_trans (metricGram_congr_matEq fac (matEq_refl _ m m))
    (matEq_trans (matEq_symm (metricGram_right_factor Z L (basis S m) m m m))
      (matEq_trans (metricGram_congr_matEq (matEq_refl Z m m) inv) (metricGram_id_basis Z m)))

/-- The comparison works in any invertible basis B diagonalizing S. -/
theorem determinant_le_of_diagonal_basis {B Z : PTm n}
    (sd : Γ ⊢[PRAAx] symmetric D m) (pd : Γ ⊢[PRAAx] positivePivots D m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant B m))
    (eq : Γ ⊢[PRAAx] matEq (metricGram S B m m) Z m m) (dz : Γ ⊢[PRAAx] isDiagMat Z m)
    (diag : Γ ⊢[PRAAx] diagLe (metricGram D B m m) (metricGram S B m m) m) :
    Γ ⊢[PRAAx] rationalLE (determinant D m) (determinant S m) := by
  have bound := symmetric_positive_gram_hadamard diagCellBody D B m Z sd pd
    (caps (matEq_symm (matEq_gramMatrix_metricGram D B m)) eq diag)
  have top := matEq_trans (matEq_gramMatrix_metricGram S B m) eq
  have prod := rationalEq_trans (determinant_congr_matEq _ _ _ top) (determinant_diag_eq_prod _ _ dz)
  have h : Γ ⊢[PRAAx] rationalLE (determinant (gramMatrix D B m) m) (determinant (gramMatrix S B m) m) :=
    RationalPositiveDefiniteInverse.rationalLE_of_rationalEq_right (rationalEq_symm prod) bound.andE₂
  apply cancel_positive_rationalLE (positive_square_of_nonzero nz)
  exact rationalLE_of_rationalEq
    (rationalEq_trans (determinant_gram _ _ _) (rationalEq_of_eq (multiply_commutative _ _)))
    (rationalEq_trans (determinant_gram _ _ _) (rationalEq_of_eq (multiply_commutative _ _))) h

theorem determinant_le (sd : Γ ⊢[PRAAx] symmetric D m) (pd : Γ ⊢[PRAAx] positivePivots D m)
    (ss : Γ ⊢[PRAAx] symmetric S m) (ps : Γ ⊢[PRAAx] positivePivots S m)
    (diag : Γ ⊢[PRAAx] diagLe (metricGram D (basis S m) m m) (metricGram S (basis S m) m m) m) :
    Γ ⊢[PRAAx] rationalLE (determinant D m) (determinant S m) :=
  determinant_le_of_diagonal_basis sd pd
    (ratInv_nonzero_det _ _ (positive_pivots_factor_nonzero S m ss ps))
    (diagonalize ss ps) (pd_metric_isDiag _ _) diag

#print axioms determinant_le_of_diagonal_basis
#print axioms determinant_le

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
