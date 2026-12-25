import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledFieldTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTransport

/-! # A field criterion from transport of a power basis

An invertible J identifies the source basis actions with powers of
a single multiplication operator in the target field. The scaled
identity transfers the determinant alternative for every vector. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalRegularTransport

open_ipra
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalBlockTriangular (subst_zeroMat)
open RationalIntegralRepresentation (scaled_field_test)
open RationalMatrixAlgebra (subst_matEq)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  subst_regRep subst_algNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F e a J T d : PTm n}

theorem field_of_powerTransport (src : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (fld : Γ ⊢[PRAAx] isRatField F a d) (reg : Γ ⊢[PRAAx] inRegAlg F a d T)
    (pj : Γ ⊢[PRAAx] nonzero (determinant J d)) (law : Γ ⊢[PRAAx] powerTransport E J T d) :
    Γ ⊢[PRAAx] isRatField E e d := by
  refine .andI src ?_
  ipra_enter [] with [src,fld,reg,pj,law] using [subst_isCommRatAlg,subst_isRatField,
    subst_inRegAlg,subst_nonzero,subst_determinant,subst_powerTransport,subst_matEq,
    subst_zeroMat,subst_regRep,subst_algNorm]
  exact scaled_field_test fld pj (scaled_identity (var 0) src fld.andE₁ reg law)

#print axioms field_of_powerTransport

end LeanProofs.IPRA.Analysis.RationalRegularTransport
