import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoarsePowerTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentRestriction

/-! # Restricted determinants of arbitrary coarse generators

Test degrees zero through the first restricted dimension. The two
dimensions may initially be different. Neither coarse generator
is required to be normal or self-adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCyclicAction (commutes restricted subst_restricted equal_dimensions determinant_of_projected_traces)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (selectedRank restricted_idempotent imageOperator)
open RationalMetricTraceInequalities (selfAdjoint orthProjector)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {G T S e c X Y m N H B P V L r K D Q W R s U U' V' L' W' R' k k' : PTm n}

theorem restricted_determinants_of_coarseTests
    (hs : Γ ⊢[PRAAx] symmetric H r) (hp : Γ ⊢[PRAAx] positivePivots H r)
    (ks : Γ ⊢[PRAAx] symmetric K s) (kp : Γ ⊢[PRAAx] positivePivots K s)
    (p : Γ ⊢[PRAAx] selfAdjoint H P r) (q : Γ ⊢[PRAAx] selfAdjoint K Q s)
    (u : Γ ⊢[PRAAx] restricted B P V' L' U r k)
    (v : Γ ⊢[PRAAx] restricted D Q W' R' U' s k')
    (tests : Γ ⊢[PRAAx] coarseTests G T S e c X Y m N H B P V L r K D Q W R s k) :
    Γ ⊢[PRAAx] k ≐ k' ⋏ rationalEq (determinant U k) (determinant U' k') := by
  have tr := traces_of_coarseTests hs hp ks kp p q tests
  have dim := equal_dimensions u v (rationalEq_of_eq tr.andE₁)
  refine .andI dim ?_
  ipra_rw [dim.eqSymm] at v using [subst_restricted]
  ipra_rw [dim.eqSymm] using [subst_rationalEq,subst_determinant]
  exact determinant_of_projected_traces u v tr.andE₂

theorem determinants_of_coarseTests
    (hs : Γ ⊢[PRAAx] symmetric H r) (hp : Γ ⊢[PRAAx] positivePivots H r)
    (ks : Γ ⊢[PRAAx] symmetric K s) (kp : Γ ⊢[PRAAx] positivePivots K s)
    (p : Γ ⊢[PRAAx] orthProjector H P r) (q : Γ ⊢[PRAAx] orthProjector K Q s)
    (bp : Γ ⊢[PRAAx] commutes B P r) (dq : Γ ⊢[PRAAx] commutes D Q s)
    (tests : Γ ⊢[PRAAx] coarseTests G T S e c X Y m N H B P V L r K D Q W R s
      (selectedRank H P r r)) :
    let a := selectedRank H P r r
    let b := selectedRank K Q s s
    Γ ⊢[PRAAx] a ≐ b ⋏ rationalEq (determinant (imageOperator H P B r) a)
      (determinant (imageOperator K Q D s) b) :=
  restricted_determinants_of_coarseTests hs hp ks kp p.andE₂ q.andE₂
    (restricted_idempotent hs hp p.andE₁ bp) (restricted_idempotent ks kp q.andE₁ dq) tests

#print axioms restricted_determinants_of_coarseTests
#print axioms determinants_of_coarseTests

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
