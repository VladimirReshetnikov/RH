import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceSymmetrization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Adjoint powers from a single intertwining equation

The adjoint of a power can be computed by powering the adjoint
of the generator. The argument needs only an invertible Gram matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16600

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra


open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalCyclicAction (power power_intertwine transpose_power)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A D m : PTm n}

theorem adjoint_pair_power (k : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul G D m m m) (matMul (transpose A m m) G m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul G (power D m k) m m m)
      (matMul (transpose (power A m k) m m) G m m m) m m :=
  matEq_symm (matEq_trans (matMul_congr_left G m m m (transpose_power A m k))
    (power_intertwine k (matEq_symm h)))

theorem rectMetricAdjoint_power (A k : PTm n) (g : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G (power A m k) m m)
      (power (rectMetricAdjoint G G A m m) m k) m m :=
  rectMetricAdjoint_eq_of_pair g (adjoint_pair_power k (rectMetricAdjoint_pair G G A m m g))

theorem powerTest_of_pair (k : PTm n) (g : Γ ⊢[PRAAx] nonzero (determinant G m))
    (h : Γ ⊢[PRAAx] matEq (matMul G D m m m) (matMul (transpose A m m) G m m m) m m) :
    Γ ⊢[PRAAx] matEq (powerTest G A m k) (matAdd (power A m k) (power D m k) m m) m m :=
  matAdd_congr_matEq (matEq_refl _ _ _) (rectMetricAdjoint_eq_of_pair g (adjoint_pair_power k h))

#print axioms adjoint_pair_power
#print axioms rectMetricAdjoint_power
#print axioms powerTest_of_pair

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
