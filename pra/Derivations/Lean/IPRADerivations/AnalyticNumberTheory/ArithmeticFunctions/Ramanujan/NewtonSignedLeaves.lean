import IPRADerivations.Algebra.FiniteAlgebra.CyclicPowerUnit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonLeafProducts
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonMomentSequence
import IPRADerivations.Combinatorics.SplitDegreeParity

/-! # Eliminate the signs from a whole degree of Newton tests

A single sign, determined by the degree, works for every monomial.
After removing it the two parities give an adjoint product or the
same product multiplied by the skew vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne)
open LeanProofs.IPRA.Combinatorics.SplitDegrees (odd_degree even_degree)
open CyclicRing (ofVector of_times of_neg of_one power of_power_succ power_difference
  of_skewMoment_of_skew adjoint times subst_times of_exact of_congr reduce_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i h r : PTm n}

theorem of_profile (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (profile N j) =
      ofVector Γ N (moment N) * (ofVector Γ N (signPower N j) *
        ofVector Γ N (power N (skew N) (j+j))) := by
  have seed : ofVector Γ N (projected N zero) = q Γ N 0 := (q_eq Γ N 0).symm
  rw [profile,of_skewMoment_of_skew _ _ hn (skew_adjoint hn),seed,moment_norm hn,
    _root_.mul_comm (adjoint hn (q Γ N 0))]
  rfl

theorem sign_difference (hi : Γ ⊢[PRAAx] le i h) (N : PTm n) :
    ofVector Γ N (signPower N (succ h)) * ofVector Γ N (signPower N i) =
      -ofVector Γ N (signPower N (monus h i)) := by
  unfold signPower
  rw [of_power_succ,of_neg,of_one,_root_.mul_neg_one,_root_.neg_mul]
  exact congrArg Neg.neg (power_difference (d := N)
    (X := rationalScale N minusOne (rationalBasis N zero))
    (by rw [of_neg,of_one,_root_.neg_mul_neg,_root_.one_mul]) hi)

private theorem signed_pair (hn : Γ ⊢[PRAAx] le two N) (hi : Γ ⊢[PRAAx] le i h) :
    Γ ⊢[PRAAx] times N (signPower N (succ h)) (leaf N i (monus h i + monus h i)) ≐
      profile N (monus h i) := by
  refine of_exact Γ N (reduce_product _ _ _ _) (reduce_product _ _ _ _) ?_
  rw [of_times,of_leaf,of_profile _ hn,← _root_.neg_neg (ofVector Γ N (signPower N (monus h i))),
    ← sign_difference hi N]
  ring

theorem signed_odd (hn : Γ ⊢[PRAAx] le two N)
    (g : Γ ⊢[PRAAx] one + two*i + r ≐ one + two*h) :
    Γ ⊢[PRAAx] times N (signPower N (succ h)) (leaf N i r) ≐ profile N (monus h i) := by
  have p := odd_degree g
  ipra_rw [p.andE₂] using [subst_times,subst_leaf]
  exact signed_pair hn p.andE₁

theorem signed_even (hn : Γ ⊢[PRAAx] le two N)
    (g : Γ ⊢[PRAAx] one + two*i + r ≐ succ (one + two*h)) :
    Γ ⊢[PRAAx] times N (signPower N (succ h)) (leaf N i r) ≐
      times N (skew N) (profile N (monus h i)) := by
  have p := even_degree g
  let j := monus h i
  have step := leaf_shift (Γ := Γ) N i (j+j)
  have pair := signed_pair hn p.andE₁
  have eq : Γ ⊢[PRAAx] leaf N i r ≐ leaf N i (succ (j+j)) := by
    ipra_congr_app leaf [.eqRefl N,.eqRefl i,p.andE₂] using [subst_leaf]
  refine CyclicRing.product_eq Γ N ?_
  rw [of_congr Γ N (eq.eqTrans step.eqSymm), ← of_congr Γ N pair,of_times,of_times,
    _root_.mul_left_comm]

#print axioms of_profile
#print axioms sign_difference
#print axioms signed_odd
#print axioms signed_even

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
