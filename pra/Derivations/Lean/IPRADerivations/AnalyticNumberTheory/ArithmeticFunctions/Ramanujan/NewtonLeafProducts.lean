import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingPowers
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProjectedAdjoint

/-! # Products of the signed monomials in the Newton recurrence

In degree 1 + 2i + r the elementary test vector is −D (−1)ⁱ Jʳ.
Multiplication by J raises its degree by one. Four times the product
of two such vectors splits into two vectors of the next degree after
the sum of their degrees. All indices are internal arithmetic terms. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne subst_minusOne)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open Ramanujan (rationalProjector)
open CyclicRing
  (ofVector of_add of_times of_neg of_one of_nat_scale of_exact times subst_times reduce_product reduce_add
   reduce_scale power subst_power of_power_zero of_power_succ of_power_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

def signPower (N i : PTm n) :=
  power N (rationalScale N minusOne (rationalBasis N zero)) i
ipra_subst signPower [subst_power,subst_rationalScale,subst_minusOne,subst_rationalBasis]

def leaf (N i r : PTm n) :=
  times N (rationalScale N minusOne (moment N)) (times N (signPower N i) (power N (skew N) r))
ipra_subst leaf [subst_times,subst_rationalScale,subst_minusOne,subst_moment,subst_signPower,
  subst_power,subst_skew]

theorem moment_fixed (Γ : List (Fm PTm n)) (N : PTm n) :
    ofVector Γ N (rationalProjector N) * ofVector Γ N (moment N) = ofVector Γ N (moment N) := by
  rw [of_moment,Algebra.FiniteSeries.BinomialSquare.D,_root_.mul_sub,_root_.sq,
    ← _root_.mul_assoc,q_fixed]

theorem of_leaf (Γ : List (Fm PTm n)) (N i r : PTm n) :
    ofVector Γ N (leaf N i r) = -ofVector Γ N (moment N) *
      (ofVector Γ N (signPower N i) * ofVector Γ N (power N (skew N) r)) := rfl

theorem leaf_initial (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] projected N one ≐ leaf N zero zero := by
  refine (moment_one hn).eqTrans (of_exact Γ N (reduce_scale _ _ _) (reduce_product _ _ _ _) ?_)
  rw [of_leaf,signPower,of_power_zero,of_power_zero,of_neg,_root_.one_mul,_root_.mul_one]

theorem leaf_shift (N i r : PTm n) :
    Γ ⊢[PRAAx] times N (skew N) (leaf N i r) ≐ leaf N i (succ r) := by
  refine of_exact Γ N (reduce_product _ _ _ _) (reduce_product _ _ _ _) ?_
  rw [of_times,of_leaf,of_leaf,of_power_succ]
  ring

private theorem split_product {A : Type*} [CommRing A] {D J E : A}
    (fixed : E * D = D) (sk : J ^ 2 = E - 4 * D) (a b c d : A) :
    4 * ((-D * (a*b)) * (-D * (c*d))) =
      -D * (a*c*(-1) * (b*d)) + -D * (a*c * (b*d*J*J)) := by
  calc
    _ = (E * D - D * J ^ 2) * (a*b*c*d) := by rw [sk]; ring
    _ = _ := by rw [fixed]; ring

theorem leaf_product (i j r s : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] rationalScale N (natCode (num 4)) (times N (leaf N i r) (leaf N j s)) ≐
      rationalAdd N (leaf N (succ (i+j)) (r+s)) (leaf N (i+j) (succ (succ (r+s)))) := by
  refine of_exact Γ N (reduce_scale _ _ _) (reduce_add _ _ _) ?_
  rw [of_nat_scale,of_times,of_add,of_leaf,of_leaf,of_leaf,of_leaf]
  simp only [signPower,of_power_succ,of_power_add,of_neg,of_one]
  exact split_product (moment_fixed Γ N) (skew_square hn) _ _ _ _

#print axioms moment_fixed
#print axioms of_leaf
#print axioms leaf_initial
#print axioms leaf_shift
#print axioms leaf_product

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
