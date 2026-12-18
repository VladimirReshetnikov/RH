import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Adjoint of an intertwiner between rational isometries

For nonsingular source and target metrics, U A = A V implies
A* U = V A*. The intertwiner A can be rectangular and singular. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H U V A m s : PTm n}

theorem adjoint_isometry_left (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (iso : Γ ⊢[PRAAx] isMetricIsometry G U m) :
    Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G G U m m) U m m m) (identityMat m) m m := by
  refine matEq_trans (matMul_congr_left U m m m
    (matMul_assoc (ratInv G m) (transpose U m m) G m m m m)) ?_
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ iso) (ratInv_mul_left G m nz))

theorem adjoint_isometry_right (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (iso : Γ ⊢[PRAAx] isMetricIsometry G U m) :
    Γ ⊢[PRAAx] matEq (matMul U (rectMetricAdjoint G G U m m) m m m) (identityMat m) m m := by
  let L := rectMetricAdjoint G G U m m
  have r := ratInv_mul_right U m (isometry_nonzero nz iso)
  have e : Γ ⊢[PRAAx] matEq L (ratInv U m) m m := by
    refine matEq_trans (matEq_symm (matMul_id_right L m m))
      (matEq_trans (matMul_congr_right L m m m (matEq_symm r)) ?_)
    exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ (adjoint_isometry_left nz iso)) (matMul_id_left _ _ _))
  exact matEq_trans (matMul_congr_right _ _ _ _ e) r

theorem intertwining_adjoint (gn : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (iu : Γ ⊢[PRAAx] isMetricIsometry G U m) (iv : Γ ⊢[PRAAx] isMetricIsometry H V s)
    (act : Γ ⊢[PRAAx] matEq (matMul U A m m s) (matMul A V m s s) m s) :
    let L := rectMetricAdjoint G H A m s
    Γ ⊢[PRAAx] matEq (matMul L U s m m) (matMul V L s s m) s m := by
  intro L
  have e := matEq_trans (matEq_symm (rectMetricAdjoint_mul G G H U A m m s gn))
    (matEq_trans (rectMetricAdjoint_congr_matEq act) (rectMetricAdjoint_mul G H H A V m s s hn))
  have h : Γ ⊢[PRAAx] matEq L (matMul (rectMetricAdjoint H H V s s) (matMul L U s m m) s s m) s m := by
    refine matEq_trans (matEq_symm (matMul_id_right L s m))
      (matEq_trans (matMul_congr_right L s m m (matEq_symm (adjoint_isometry_left gn iu))) ?_)
    exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ e) (matMul_assoc _ _ _ _ _ _ _))
  exact matEq_symm (matEq_trans (matMul_congr_right V s s m h)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ (adjoint_isometry_right hn iv)) (matMul_id_left _ _ _))))

#print axioms adjoint_isometry_left
#print axioms adjoint_isometry_right
#print axioms intertwining_adjoint

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
