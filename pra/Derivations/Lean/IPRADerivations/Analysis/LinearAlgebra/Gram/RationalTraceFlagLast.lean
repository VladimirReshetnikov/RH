import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalForwardLastIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderDet
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePositiveAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneExtension

/-! # Invertibility of the last flag coefficient on the original action

The positive extension fixes the standard frame. Move the flag
identity to the isometry and read the last coordinate in the
nonsingular scaled trace form. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (scaled_nonzero)
open RationalMetricPairing (isometry_nonzero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X d F L R r m U : PTm n}

theorem RationalMatrixAlgebra.fixed_action
    (fix : Γ ⊢[PRAAx] matEq (matMul U F d d r) F d r)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul X F d d r) L d r m) (matMul F R d r m) d m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (matMul U X d d d) F d d r) L d r m)
      (matMul F R d r m) d m :=
  matEq_trans (matMul_congr_left L _ _ _ (matMul_assoc U X F d d d r))
    (matEq_trans (matMul_assoc U _ L d d r m)
      (matEq_trans (matMul_congr_right U _ _ _ eq)
        (matEq_trans (matEq_symm (matMul_assoc U F R d d r m)) (matMul_congr_left R _ _ _ fix))))

namespace RationalIntegralPlane

variable {A P N g s h u T Y D V Z : PTm n}

theorem flag_last_nonzero
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s)) (width : Γ ⊢[PRAAx] r ≐ s*h)
    (st : Γ ⊢[PRAAx] symmetric T h) (nt : Γ ⊢[PRAAx] nonzero (determinant T h))
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h)
    (motion : Y = matMul (positiveAction A N g s h) X (u*h) (u*h) (u*h))
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (u*h))) :
    let p := g*h
    let d := u*h
    let J := traceForm T (lattice N g s h) u h
    let F := inclusions p h r
    (Γ ⊢[PRAAx] matEq (metricGram J Y d d) J d d) →
    (Γ ⊢[PRAAx] matEq (matMul (matMul X F d d (r+h))
      (vcatMat D (identityMat h) r h h) d (r+h) h) (matMul F (vcatMat V Z r h h) d (r+h) h) d h) →
    (Γ ⊢[PRAAx] nonzero (determinant Z h)) := by
  intro p d J F iso last
  let x := rows (middleChange P N (monus g one*h) h) p h r
  have rank : Γ ⊢[PRAAx] g ≐ monus g one+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have part : Γ ⊢[PRAAx] g*h ≐ monus g one*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have size : Γ ⊢[PRAAx] u*h ≐ g*h+h+(r+r) := by ipra_rw [dim,width]; ipra_ring
  have fix : Γ ⊢[PRAAx] matEq (matMul (positiveAction A N g s h) F d d (r+h)) F d (r+h) := by
    unfold positiveAction
    ipra_rw [← width] using [subst_matEq,subst_matMul,subst_extendPositive]
    exact extension_fixes _ _ size
  have moved := fixed_action fix last
  rw [← motion] at moved
  have fr := inclusion_frame P N part size
  have row := source_frame_rows pos dim width st hn norm
  exact isometry_nonzero (scaled_nonzero hn nt) (x.forward_last_isometry width fr row ny iso moved)

#print axioms RationalMatrixAlgebra.fixed_action
#print axioms flag_last_nonzero

end RationalIntegralPlane
end LeanProofs.IPRA.Analysis
