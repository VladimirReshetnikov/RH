import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageAnnihilator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # The image residual is an orthogonal projection

The inner inverse uses the reader in the identity metric.
Consequently its residual operator is contractive in the
Hilbert–Schmidt norm, even for dependent columns. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 19600

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open RationalArgmin (rationalLE)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (orthProjector orthProjector_complement hsNormSq
  hsNormSq_left_projector_le)
open RationalOrthogonalBasis (orthProjector_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem annihilator_orthogonal (B m k : PTm n) :
    Γ ⊢[PRAAx] orthProjector (identityMat m) (annihilator B m k) m := by
  have pr := RationalImageProjector.image B k (sym (Γ := Γ) m) (pivots m)
  exact orthProjector_complement
    (orthProjector_congr_matEq (matEq_symm pr.andE₂.andE₁) pr.andE₁)

theorem annihilator_contracts (B A m k r : PTm n) :
    let I := identityMat m
    let J := identityMat r
    Γ ⊢[PRAAx] rationalLE (hsNormSq I J (matMul (annihilator B m k) A m m r) m r)
      (hsNormSq I J A m r) :=
  hsNormSq_left_projector_le (identityMat m) (identityMat r) (annihilator B m k) A m r
    (sym m) (pivots m) (sym r) (pivots r) (annihilator_orthogonal B m k)

#print axioms annihilator_orthogonal
#print axioms annihilator_contracts

end LeanProofs.IPRA.Analysis.RationalInnerInverse
