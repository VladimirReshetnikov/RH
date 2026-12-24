import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProfileRows

/-! # The two weights for projected Newton tests

Use H₀ + H₁ in odd degree and −2 J H₀ in even degree. The factors
of four and two in these choices avoid fractional coefficients
in the tests at the identity dilation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne subst_minusOne)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.PTm (num)
open CyclicRing (ofVector of_times of_neg of_nat_scale of_add of_congr of_exact
  times subst_times reduce_scale reduce_add)
open Ramanujan (rationalProjector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

def oddWeight (N : PTm n) := rationalAdd N (profile N zero) (profile N one)
ipra_subst oddWeight [subst_rationalAdd,subst_profile]

def evenWeight (N : PTm n) :=
  rationalScale N minusOne (rationalScale N (natCode (num 2)) (times N (profile N zero) (skew N)))
ipra_subst evenWeight [subst_rationalScale,subst_minusOne,subst_natCode,subst_times,subst_profile,
  subst_skew,PTm.subst_num]

theorem oddWeight_fixed (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (rationalProjector N) * ofVector Γ N (oddWeight N) =
      ofVector Γ N (oddWeight N) := by
  rw [oddWeight,of_add,_root_.mul_add,profile_fixed zero hn,profile_fixed one hn]

theorem of_evenWeight (Γ : List (Fm PTm n)) (N : PTm n) :
    ofVector Γ N (evenWeight N) =
      -(2 * (ofVector Γ N (profile N zero) * ofVector Γ N (skew N))) := by
  rw [evenWeight,of_neg,of_nat_scale,of_times,Nat.cast_ofNat]

theorem evenWeight_fixed (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (rationalProjector N) * ofVector Γ N (evenWeight N) =
      ofVector Γ N (evenWeight N) := by
  rw [of_evenWeight,_root_.mul_neg,_root_.mul_left_comm,
    ← _root_.mul_assoc (ofVector Γ N (rationalProjector N)),profile_fixed zero hn]

theorem profile_skew (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (profile N (succ j)) =
      -ofVector Γ N (skew N) ^ 2 * ofVector Γ N (profile N j) := by
  rw [profile_next j hn,skew_square hn,_root_.neg_sub,_root_.sub_mul,profile_fixed j hn]

theorem oddWeight_four (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] rationalScale N (natCode (num 4)) (times N (oddWeight N) (profile N j)) ≐
      rationalAdd N (rationalAdd N (profile N j)
        (rationalScale N (natCode (num 2)) (profile N (succ j)))) (profile N (succ (succ j))) := by
  refine of_exact Γ N (reduce_scale _ _ _) (reduce_add _ _ _) ?_
  rw [of_nat_scale,of_times,oddWeight,of_add,of_add,of_add,of_nat_scale,
    profile_next zero hn,of_congr Γ N (profile_zero hn),profile_next (succ j) hn,profile_next j hn]
  ring

theorem evenWeight_four (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] rationalScale N (natCode (num 4))
      (times N (evenWeight N) (times N (skew N) (profile N j))) ≐
      rationalScale N (natCode (num 2)) (rationalAdd N (profile N (succ j))
        (profile N (succ (succ j)))) := by
  refine of_exact Γ N (reduce_scale _ _ _) (reduce_scale _ _ _) ?_
  rw [of_nat_scale,of_times,of_evenWeight,of_times,of_nat_scale,of_add,
    of_congr Γ N (profile_zero hn),profile_next (succ j) hn,profile_skew j hn]
  ring

#print axioms oddWeight_fixed
#print axioms of_evenWeight
#print axioms evenWeight_fixed
#print axioms profile_skew
#print axioms oddWeight_four
#print axioms evenWeight_four

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
