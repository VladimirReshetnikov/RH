import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstrainedResidual
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformError

/-! # Entrywise error from the computed residual

A bound on the annihilator projection controls each required
comparison. The homogeneous equations are still satisfied exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 828000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open GaussianPolynomialDeterminantTerms (cell)
open RationalFiniteSum (near)
open RationalGaussianEmbedding (bounded_abs_iff)
open RationalInnerInverse (constrainedSolution constrainedResidual constrainedResidual_eq)
open RationalMatrixTraceAndProjectors (matSub matSub_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D H m k t r i j T : PTm n}

theorem near_of_small_difference (ht : Γ ⊢[PRAAx] le one T)
    (e : Γ ⊢[PRAAx] smallEntries (matSub A B m r) m r one T)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] near (cell A i j) (cell B i j) T := by
  have z := (bounded_abs_iff _ one ht).iffMp (smallEntries_at e hi hj)
  unfold near
  ipra_rw [← matSub_at A B m r i j hi hj] using
    [RationalArgmin.subst_rationalLE,GaussianRationalL1.subst_scalarAbs]
  exact z

theorem near_of_small_residual (ht : Γ ⊢[PRAAx] le one T)
    (e : Γ ⊢[PRAAx] smallEntries (constrainedResidual C D H m k t r) m r one T)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    let W := constrainedSolution C D H m k t r
    Γ ⊢[PRAAx] near (cell H i j) (cell (matMul C W m k r) i j) T :=
  near_of_small_difference ht
    (smallEntries_congr (constrainedResidual_eq C D H m k t r) e) hi hj

#print axioms near_of_small_difference
#print axioms near_of_small_residual

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
