import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingConjugation
import IPRADerivations.Algebra.ProjectedReciprocals
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonRingMoments
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RamanujanDilation

/-! # Adjoint of the projected Newton seed

The seed and its adjoint sum to the projector. Consequently the
first moment is an adjoint product, and its fourfold multiple minus
the projector is the adjoint product of the skew part. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne subst_minusOne)
open CyclicRing (ofVector of_add of_neg of_times of_conjugate of_exact adjoint basis_mul_adjoint
  adjoint_involutive times subst_times reduce_add reduce_product)
open Ramanujan (rationalProjector dilation_rationalProjector of_rationalProjector_idempotent)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

theorem adjoint_projector (hn : Γ ⊢[PRAAx] le two N) :
    adjoint hn (ofVector Γ N (rationalProjector N)) = ofVector Γ N (rationalProjector N) :=
  dilation_rationalProjector hn (ModularArithmetic.minus_one_unit N (Common.pos_of_two_le hn))

theorem seed_adjoint_sum (hn : Γ ⊢[PRAAx] le two N) :
    q Γ N 0 + adjoint hn (q Γ N 0) = ofVector Γ N (rationalProjector N) := by
  have fixed := congrArg (adjoint hn) (q_fixed Γ N 0)
  have seed := congrArg (adjoint hn) (q_zero hn)
  rw [map_mul,adjoint_projector] at fixed
  rw [map_add,map_mul,adjoint_projector] at seed
  exact ProjectedReciprocals.sum (of_rationalProjector_idempotent Γ N)
    (q_fixed Γ N 0) fixed (basis_mul_adjoint hn (i := one) hn) (q_zero hn) seed

theorem moment_norm (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (moment N) = q Γ N 0 * adjoint hn (q Γ N 0) := by
  rw [of_moment,FiniteSeries.BinomialSquare.D]
  have h := congrArg (· * q Γ N 0) (seed_adjoint_sum hn)
  rw [_root_.add_mul,q_fixed,← _root_.sq] at h
  exact (_root_.sub_eq_of_eq_add (h.symm.trans (_root_.add_comm ..))).trans (_root_.mul_comm ..)

theorem moment_product (hn : Γ ⊢[PRAAx] le two N) :
    let R := projected N zero
    Γ ⊢[PRAAx] moment N ≐ times N R (cyclicConjugate N R) := by
  dsimp only
  refine of_exact Γ N (reduce_add _ _ _) (reduce_product _ _ _ _) ?_
  rw [moment_norm hn,of_times,of_conjugate _ hn,q_eq]
  rfl

def skew (N : PTm n) :=
  let R := projected N zero
  rationalAdd N R (rationalScale N minusOne (cyclicConjugate N R))
ipra_subst skew [subst_rationalAdd,subst_projected,subst_rationalScale,subst_minusOne,
  subst_cyclicConjugate]

theorem of_skew (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (skew N) = q Γ N 0 - adjoint hn (q Γ N 0) := by
  unfold skew
  dsimp only
  rw [of_add,of_neg,of_conjugate _ hn,q_eq,sub_eq_add_neg]
  rfl

theorem skew_adjoint (hn : Γ ⊢[PRAAx] le two N) :
    adjoint hn (ofVector Γ N (skew N)) = -ofVector Γ N (skew N) := by
  rw [of_skew hn,map_sub,adjoint_involutive,neg_sub]

theorem skew_square (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (skew N) ^ 2 =
      ofVector Γ N (rationalProjector N) - 4 * ofVector Γ N (moment N) := by
  rw [of_skew hn,moment_norm hn]
  exact ProjectedReciprocals.square (of_rationalProjector_idempotent Γ N) (seed_adjoint_sum hn)

#print axioms adjoint_projector
#print axioms seed_adjoint_sum
#print axioms moment_norm
#print axioms moment_product
#print axioms of_skew
#print axioms skew_adjoint
#print axioms skew_square

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
