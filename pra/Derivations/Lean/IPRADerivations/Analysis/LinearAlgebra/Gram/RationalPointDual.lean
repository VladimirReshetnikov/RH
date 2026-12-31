import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointLattice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualWitness

/-! # Uniform denominator for the inverse Gram matrix of a patched lattice

An integral witness for the scaled inverse trace metric works for the
new Gram matrix at every prime. Only one direction of local containment
is needed for this transfer. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockAlgebraLiftExchange (ratInv_blockMetric)
open RationalDeterminantOrder (dualWitness subst_dualWitness dual_bounds)
open RationalDivision (rationalEq_refl)
open RationalGramPullback (metricGram_nonzero_factors metricGram_pullback)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer integer_of_rectTests rectTests)
open RationalKernelProduct (cancel_left cancel_right)
open RationalKroneckerProduct (integralRect_matKron matKron_scale_right)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalNonzero (nonzero_of_rationalEq)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric determinant_blockMetric_nonzero
  isCommRatAlg subst_isCommRatAlg)
open RationalSymmetricFactorization (symmetric subst_symmetric symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W G Z H X N m h r s : PTm n}

namespace RationalGramPullback

theorem inverse_of_pullback (nz : Γ ⊢[PRAAx] nonzero (determinant W m))
    (eq : Γ ⊢[PRAAx] matEq (metricGram G Z m m) W m m) :
    Γ ⊢[PRAAx] matEq (ratInv G m)
      (matMul (matMul Z (ratInv W m) m m m) (transpose Z m m) m m m) m m := by
  have factors := metricGram_nonzero_factors
    (nonzero_of_rationalEq nz (determinant_congr_matEq _ _ _ eq))
  apply cancel_right factors.andE₁
  apply cancel_right factors.andE₂
  unfold metricGram at eq
  ipra_mat_mul [eq,ratInv_mul_left G m factors.andE₁,ratInv_mul_left W m nz]

theorem integral_inverse_of_pullback (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant W m))
    (eq : Γ ⊢[PRAAx] matEq (metricGram G Z m m) W m m)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (iw : Γ ⊢[PRAAx] integralRect p (scaleMat s (ratInv W m) m m) m m) :
    Γ ⊢[PRAAx] integralRect p (scaleMat s (ratInv G m) m m) m m := by
  have e := scaleMat_congr_matEq (rationalEq_refl s) (inverse_of_pullback nz eq)
  have step := matEq_trans e (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
  ipra_mat_integral using matEq_trans step
    (matMul_congr_left (transpose Z m m) m m m (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))

end RationalGramPullback

namespace RationalDeterminantOrder

theorem integral_dual_block (U : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H h))
    (w : Γ ⊢[PRAAx] dualWitness H X h r N) (ix : Γ ⊢[PRAAx] integerRect X r h) :
    Γ ⊢[PRAAx] integralRect p
      (scaleMat (natCode N) (ratInv (blockMetric H U h) (U*h)) (U*h) (U*h)) (U*h) (U*h) := by
  have image := matEq_trans (scaleMat_mul_left (natCode N) H (ratInv H h) h h h)
    (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_mul_right H h nz))
  have e := cancel_left nz (matEq_trans image (matEq_symm w.andE₂.andE₁))
  have ih : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode N) (ratInv H h) h h) h h := by
    unfold metricGram at e
    ipra_mat_integral [integral_of_integer hp ix] using e
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_blockMetric H U h nz))
      (matEq_symm (matKron_scale_right _ _ _ _ _ _ _)))
    (integralRect_matKron _ _ _ _ _ _ _ hp (integralRect_identityMat _ _ hp) ih)

end RationalDeterminantOrder

namespace RationalDoubleCoset

theorem integral_point_dual {B g : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant W m))
    (b : Γ ⊢[PRAAx] RationalLatticePresentation.basisAt p B g m)
    (iso : Γ ⊢[PRAAx] matEq (metricGram W g m m) W m m)
    (iw : Γ ⊢[PRAAx] integralRect p (scaleMat s (ratInv W m) m m) m m) :
    Γ ⊢[PRAAx] integralRect p (scaleMat s (ratInv (metricGram W B m m) m) m m) m m := by
  have pull := metricGram_pullback (matEq_symm (mul_frame B g m b.andE₁))
    (matEq_refl (metricGram W B m m) m m)
  exact RationalGramPullback.integral_inverse_of_pullback hp nz
    (matEq_trans (matEq_symm pull) iso) b.andE₂.andE₂ iw

variable {L : PTm 2} {E a U D t : PTm n}

theorem point_dual (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) (sym : Γ ⊢[PRAAx] symmetric H h)
    (w : Γ ⊢[PRAAx] dualWitness H X h r N) (ix : Γ ⊢[PRAAx] integerRect X r h) :
    let m := U*h
    let G := metricGram (blockMetric H U h) (pointBasis L m D t) m m
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode N) (ratInv G m) m m) m m := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [alg,f,sym,w,ix] using [rectTests,subst_prime,subst_integralRect,
    subst_scaleMat,subst_natCode,subst_ratInv,subst_metricGram,subst_blockMetric,subst_pointBasis,
    subst_isCommRatAlg,subst_isometricPoint,subst_symmetric,subst_dualWitness,subst_integerRect]
  have nz := symmetric_positive_nonzero _ _ sym (dual_bounds sym w).andE₁
  exact integral_point_dual hp (determinant_blockMetric_nonzero _ nz)
    (point_basis_at hp (valid_point f)) (isometric_at hp alg f).andE₂
    (RationalDeterminantOrder.integral_dual_block _ hp nz w ix)

#print axioms RationalGramPullback.inverse_of_pullback
#print axioms RationalGramPullback.integral_inverse_of_pullback
#print axioms RationalDeterminantOrder.integral_dual_block
#print axioms point_dual

end RationalDoubleCoset
end LeanProofs.IPRA.Analysis
