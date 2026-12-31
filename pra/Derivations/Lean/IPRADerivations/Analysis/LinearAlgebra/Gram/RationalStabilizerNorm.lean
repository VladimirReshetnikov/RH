import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalBlockGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnitaryGap
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitaryLocalFactor

/-! # Detecting a trivial stabilizer by the norm of its displacement

The change of basis at a single prime is computed in an isometric
frame. If its displacement is a fixed similitude times an integral
regular matrix, the global squared displacement divided by the
multiplier is integral at this prime. The frame can vary with the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 41000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (divide subst_divide positive_nonzero)
open RationalKroneckerProduct (symmetric_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (integral_rect_adjoint)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq integral_norm_of_frame_factor
  matEq_of_integral_distance)
open RationalNormRows (pair conjugatePair repeat_similitude)
open RationalPositiveDefiniteEquivalence (symmetric_identityMat positivePivots_blockMetric)
open RationalPositiveDefiniteInverse (ratInv_mul_right)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram blockMetric subst_blockMetric
  determinant_blockMetric_nonzero)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C U h A B k p γ g W : PTm n}

def displacementRatio (E C U h γ k : PTm n) :=
  let G := blockMetric (basisTraceGram E C h) U h
  let m := U*h
  divide (hsNormSq G G (matSub γ (identityMat m) m m) m m) (natCode k)

ipra_subst displacementRatio [subst_divide,subst_hsNormSq,subst_matSub,subst_identityMat,
  subst_blockMetric,subst_basisTraceGram,subst_natCode]

theorem integral_displacement (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (ab : Γ ⊢[PRAAx] pair A B h k) (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B)
    (ig : Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) U h g)
    (rw' : Γ ⊢[PRAAx] isBlockAlgMat E a U U h W)
    (iw : Γ ⊢[PRAAx] integralRect p W (U*h) (U*h))
    (eq : let m := U*h
      Γ ⊢[PRAAx] matEq (matSub (transport g g γ m) (identityMat m) m m)
        (matMul (blockMetric A U h) W m m m) m m) :
    Γ ⊢[PRAAx] integral p (displacementRatio E C U h γ k) := by
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,basis,ic,unit,d⟩
  have nz := symmetric_positive_nonzero _ _ d.andE₁ d.andE₂.andE₁
  have adj := integral_rect_adjoint hp basis hh unit ic star nz rw' iw
  refine integral_norm_of_frame_factor hp (positive_nonzero (positive_natCode_of_pos hk))
    (determinant_blockMetric_nonzero U nz) ig.andE₂ ?_
    (repeat_similitude U star nz ab cg) iw adj
  refine matEq_trans ?_ (matMul_congr_right g _ _ _ eq)
  unfold transport frame
  ipra_mat_expr [ratInv_mul_right g _ ig.andE₁.andE₂]

theorem fixed_of_displacement (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (iso : Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) U h γ)
    (gap : Γ ⊢[PRAAx] lt (num 4*(U*h)) k)
    (localTests : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ integral (var 0)
      (Syn.shift (displacementRatio E C U h γ k)))) :
    Γ ⊢[PRAAx] matEq γ (identityMat (U*h)) (U*h) (U*h) := by
  unfold traceBasis at b
  ipra_rcases b as ⟨_,star,_,_,_,d⟩
  let H := basisTraceGram E C h
  have sym := symmetric_matKron (identityMat U) H U h (symmetric_identityMat U) d.andE₁
  have pos := positivePivots_blockMetric H U h d.andE₁ d.andE₂.andE₁
  exact matEq_of_integral_distance sym pos iso.andE₂ (identity_isometry H U star.andE₁).andE₂
    gap localTests

#print axioms subst_displacementRatio
#print axioms integral_displacement
#print axioms fixed_of_displacement

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
