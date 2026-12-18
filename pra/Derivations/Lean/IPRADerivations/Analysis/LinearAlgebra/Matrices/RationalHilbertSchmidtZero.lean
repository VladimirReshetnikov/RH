import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceRankBound

/-! # A rectangular matrix of vanishing Hilbert–Schmidt norm is zero

Cauchy–Schwarz kills its pairing with every test matrix. With identity
metrics the transposes of the matrix units then recover every entry. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalEq rationalLE rationalLE_congr antisymm subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_recode rationalEq_trans
  rationalEq_refl multiply_zero_left multiply_zero_right multiply_rationalEq_congr reciprocal
  multiply_one_right multiply_reciprocal_right)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalIdentityMetric (sym pivots)
open RationalLocalOptimalCarry (transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (trace_unit_entry matTrace matTrace_congr_matEq matTrace_mul_cyclic)
open RationalPositiveDefiniteInverse (sq_nonneg)
open RationalRealification (adjoint_id_metric)
open RationalSymmetricFactorization (symmetric positivePivots)
open private zero_or_nonzero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A m s x : PTm n}

private theorem square_zero (h : Γ ⊢[PRAAx] rationalLE (multiply x x) scalarZero) :
    Γ ⊢[PRAAx] rationalEq x scalarZero := by
  have z := antisymm h (sq_nonneg x)
  ipra_cases (zero_or_nonzero x) as [hz,hn] with [z]
  · exact hz
  have e := (multiply_associative x x (reciprocal x)).eqTrans
    ((multiply_congr (.eqRefl _) (multiply_reciprocal_right x hn)).eqTrans (multiply_one_right _))
  refine rationalEq_trans (rationalEq_symm (rationalEq_recode _)) (rationalEq_of_eq ?_)
  exact e.eqSymm.eqTrans ((multiply_rationalEq_congr z (rationalEq_refl _)).eqTrans
    (multiply_zero_left _))

theorem hsInner_zero_of_norm (W : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] rationalLE (hsNormSq G H A m s) scalarZero) :
    Γ ⊢[PRAAx] rationalEq (hsInner G H W A m s) scalarZero := by
  have z := antisymm h (hsNormSq_nonneg _ _ _ _ _ gs gp hs hp)
  exact square_zero (rationalLE_congr (.eqRefl _)
    ((multiply_rationalEq_congr (rationalEq_refl _) z).eqTrans (multiply_zero_right _))
    (hs_cauchy_schwarz G H W A m s gs gp hs hp))

theorem trace_zero_of_hsNormSq (W : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (hsNormSq (identityMat m) (identityMat s) A m s) scalarZero) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul A W m s m) m) scalarZero := by
  have e := matEq_trans (adjoint_id_metric (Γ := Γ) (transpose W s m) m s) (transpose_transpose W s m)
  have tr := (matTrace_mul_cyclic A W m s).eqTrans (matTrace_congr_matEq
    (matMul_congr_left _ _ _ _ (matEq_symm e)))
  exact rationalEq_trans (rationalEq_of_eq tr)
    (hsInner_zero_of_norm _ (sym m) (pivots m) (sym s) (pivots s) h)

theorem zero_of_hsNormSq
    (h : Γ ⊢[PRAAx] rationalLE (hsNormSq (identityMat m) (identityMat s) A m s) scalarZero) :
    Γ ⊢[PRAAx] matEq A (zeroMat m s) m s := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_hsNormSq,subst_identityMat,subst_scalarZero,
    RationalArgmin.subst_rationalLE,subst_zeroMat,subst_cell,subst_rationalEq]
  exact rationalEq_trans (rationalEq_symm (trace_unit_entry _ hi hj))
    (rationalEq_trans (trace_zero_of_hsNormSq _ h) (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm))

#print axioms hsInner_zero_of_norm
#print axioms trace_zero_of_hsNormSq
#print axioms zero_of_hsNormSq

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
