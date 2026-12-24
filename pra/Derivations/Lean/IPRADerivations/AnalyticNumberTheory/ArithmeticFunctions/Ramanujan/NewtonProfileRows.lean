import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonSignedLeaves

/-! # Three odd Newton rows in the basis of adjoint products

Multiplication by four times the initial moment adds one consecutive
profile to the current one. At degrees one, three and five this gives
a triangular system with positive coefficients after the overall sign
is removed. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries.BinomialSquare (q_three q_five)
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.PTm (num)
open Ramanujan (rationalProjector)
open CyclicRing (ofVector of_add of_neg of_times of_nat_scale of_exact of_congr
  of_conjugate skewMoment_succ reduce_add reduce_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

theorem profile_fixed (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (rationalProjector N) * ofVector Γ N (profile N j) =
      ofVector Γ N (profile N j) := by
  rw [of_profile j hn,← _root_.mul_assoc,moment_fixed]

theorem profile_next (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (profile N (succ j)) =
      4 * ofVector Γ N (moment N) * ofVector Γ N (profile N j) -
        ofVector Γ N (profile N j) := by
  have h := skewMoment_succ (projected N zero) (skew N) j hn
  calc
    _ = ofVector Γ N (profile N j) *
        (-ofVector Γ N (skew N) * ofVector Γ N (skew N)) := by
      refine (of_congr Γ N h).trans ?_
      rw [of_times,of_times,of_conjugate _ hn,skew_adjoint hn]
      rfl
    _ = _ := by
      rw [_root_.neg_mul,← _root_.sq,skew_square hn,_root_.neg_sub,
        _root_.mul_comm,_root_.sub_mul,profile_fixed j hn]

theorem row_profile_one (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] projected N one ≐ rationalScale N minusOne (profile N zero) := by
  refine (moment_one hn).eqTrans (of_exact Γ N (reduce_scale _ _ _) (reduce_scale _ _ _) ?_)
  rw [of_neg,of_neg,of_congr Γ N (profile_zero hn)]

theorem row_profile_three (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] rationalScale N (natCode (num 2)) (projected N (num 3)) ≐
      rationalAdd N (profile N zero) (rationalScale N (natCode (num 3)) (profile N one)) := by
  refine of_exact Γ N (reduce_scale _ _ _) (reduce_add _ _ _) ?_
  rw [of_nat_scale,of_add,of_nat_scale,profile_next zero hn,of_congr Γ N (profile_zero hn),
    of_moment,← q_eq,q_three (row hn)]
  ring

theorem row_profile_five (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] rationalScale N (natCode (num 2)) (projected N (num 5)) ≐
      rationalScale N minusOne (rationalAdd N (rationalScale N (natCode (num 2)) (profile N zero))
        (rationalScale N (natCode (num 15)) (rationalAdd N (profile N one) (profile N two)))) := by
  refine of_exact Γ N (reduce_scale _ _ _) (reduce_scale _ _ _) ?_
  rw [of_nat_scale,of_neg,of_add,of_nat_scale,of_nat_scale,of_add,
    profile_next one hn,profile_next zero hn,of_congr Γ N (profile_zero hn),
    of_moment,← q_eq,q_five (row hn)]
  ring

#print axioms profile_fixed
#print axioms profile_next
#print axioms row_profile_one
#print axioms row_profile_three
#print axioms row_profile_five

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
