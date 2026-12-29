import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceSymmetrization

/-! # One commuting action for all symmetrized power tests

If K commutes with an operator and its adjoint, then every power of K
does too. Reversing the products proves commutation with the adjoint
of that power. A nonzero rescaling of the adjoint suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalCyclicAction (commutes flip commute_add commute_scale commute_power)
open RationalDivision (reciprocal)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_mul_left matEq_scaleMat_reciprocal)
open RationalMatrixTranspose (transpose_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G T S X K m δ : PTm n}

theorem commutes_rectMetricAdjoint
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (pair : Γ ⊢[PRAAx] matEq (matMul G S m m m) (matMul (transpose T m m) G m m m) m m)
    (sk : Γ ⊢[PRAAx] commutes S K m) :
    Γ ⊢[PRAAx] commutes T (rectMetricAdjoint G G K m m) m := by
  have nz := symmetric_positive_nonzero G m gs gp
  have t := adjoint_pair_flip gs gs pair
  have k := rectMetricAdjoint_pair G G K m m nz
  exact cancel_left nz (ipra_chain matEq_trans with matEq_symm [
    adjoint_pair_mul k t, matMul_congr_left G m m m (transpose_congr_matEq (flip sk)),
    ← adjoint_pair_mul t k])

theorem commutes_powerTest (i : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (nz : Γ ⊢[PRAAx] nonzero δ) (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (tk : Γ ⊢[PRAAx] commutes T K m) (sk : Γ ⊢[PRAAx] commutes S K m) :
    Γ ⊢[PRAAx] commutes T (powerTest G K m i) m := by
  have pair := matEq_trans (scaleMat_mul_left (reciprocal δ) G S m m m)
    (matEq_symm (matEq_scaleMat_reciprocal nz (matEq_symm adj)))
  have h := flip (commute_scale (reciprocal δ) (flip sk))
  exact commute_add (commute_power i tk) (commutes_rectMetricAdjoint gs gp pair (commute_power i h))

theorem commutes_powerTest_self (i : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (sx : Γ ⊢[PRAAx] selfAdjoint G X m) (xk : Γ ⊢[PRAAx] commutes X K m) :
    Γ ⊢[PRAAx] commutes X (powerTest G K m i) m := by
  have h := commute_power i xk
  exact commute_add h (commutes_rectMetricAdjoint gs gp sx h)

#print axioms commutes_rectMetricAdjoint
#print axioms commutes_powerTest
#print axioms commutes_powerTest_self

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
