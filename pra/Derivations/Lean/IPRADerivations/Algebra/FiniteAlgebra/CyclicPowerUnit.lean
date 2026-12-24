import IPRADerivations.Algebra.FiniteAlgebra.CyclicPowerAdjoint

/-! # Internal powers of an involution in the cyclic ring

The square of every power is the identity. Hence two exponents
differing by an even term give the same power. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {d X i h : PTm n}

theorem power_unit (d k : PTm n) :
    Γ ⊢[PRAAx] power d (rationalBasis d zero) k ≐ reduce d (rationalBasis d zero) := by
  ipra_induct k using [subst_power,subst_reduce,subst_rationalBasis]
  · exact power_zero _ _
  · ipra_step [ih] using [subst_power,subst_reduce,subst_rationalBasis]
    ipra_scope j _ Δ shifting [d]
    refine (power_succ d' _ j).eqTrans (of_exact Δ d' (reduce_product _ _ _ _) (reduce_twice _ _) ?_)
    refine (_root_.mul_one (ofVector Δ d' (power d' (rationalBasis d' zero) j))).trans ?_
    exact of_congr Δ d' ih

theorem of_power_unit (Γ : List (Fm PTm n)) (d k : PTm n) :
    ofVector Γ d (power d (rationalBasis d zero) k) = 1 :=
  (of_congr Γ d (power_unit d k)).trans (of_reduce Γ d _)

theorem power_involution (k : PTm n) (hx : ofVector Γ d X * ofVector Γ d X = 1) :
    ofVector Γ d (power d X k) * ofVector Γ d (power d X k) = 1 := by
  rw [← of_power_times]
  exact (of_power_congr k (X := times d X X) (Y := rationalBasis d zero) hx).trans
    (of_power_unit Γ d k)

theorem power_difference (hx : ofVector Γ d X * ofVector Γ d X = 1)
    (hi : Γ ⊢[PRAAx] le i h) :
    ofVector Γ d (power d X h) * ofVector Γ d (power d X i) =
      ofVector Γ d (power d X (monus h i)) := by
  have split : Γ ⊢[PRAAx] power d X h ≐ power d X (i + monus h i) := by
    ipra_congr_app power [.eqRefl d,.eqRefl X,eq_add_of_le hi] using [subst_power]
  rw [of_congr Γ d split,of_power_add,_root_.mul_right_comm,power_involution i hx,_root_.one_mul]

#print axioms power_unit
#print axioms of_power_unit
#print axioms power_involution
#print axioms power_difference

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
