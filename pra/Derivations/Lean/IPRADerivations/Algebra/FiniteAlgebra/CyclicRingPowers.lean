import IPRADerivations.Algebra.FiniteAlgebra.CyclicRing
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Rational cyclic powers with an internal exponent

Starting the recursion at the reduced unit makes every power canonical.
The exponent addition law then holds for the packed codes themselves. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def powerBase : PTm 1 :=
  reduce (fstT (var 0)) (rationalBasis (fstT (var 0)) zero)

private def powerStep : PTm 3 :=
  times (fstT (var 2)) (var 1) (sndT (var 2))

def power (d X k : PTm n) := ap2 (rec2 powerBase powerStep) k (pairT d X)
ipra_subst power [subst_pairT]

theorem power_zero (d X : PTm n) :
    Γ ⊢[PRAAx] power d X zero ≐ reduce d (rationalBasis d zero) := by
  refine (rec2_zero powerBase powerStep (pairT d X)).eqTrans ?_
  ipra_eval [powerBase,subst_reduce,subst_rationalBasis]

theorem power_succ (d X k : PTm n) :
    Γ ⊢[PRAAx] power d X (succ k) ≐ times d (power d X k) X := by
  refine (rec2_succ powerBase powerStep k (pairT d X)).eqTrans ?_
  ipra_eval [powerStep,subst_times]

theorem reduce_power (d X k : PTm n) :
    Γ ⊢[PRAAx] reduce d (power d X k) ≐ power d X k := by
  ipra_cases zero_or_succ k as [hz,hs]
  · ipra_rw [hz,power_zero] using [subst_power,subst_reduce]
    exact reduce_twice _ _
  · ipra_rw [hs,power_succ] using [subst_power,subst_reduce]
    exact reduce_product _ _ _ _

theorem of_power_zero (Γ : List (Fm PTm n)) (d X : PTm n) :
    ofVector Γ d (power d X zero) = 1 :=
  (of_congr Γ d (power_zero d X)).trans (of_reduce Γ d _)

theorem of_power_succ (Γ : List (Fm PTm n)) (d X k : PTm n) :
    ofVector Γ d (power d X (succ k)) = ofVector Γ d (power d X k) * ofVector Γ d X :=
  of_congr Γ d (power_succ d X k)

theorem power_add (d X m k : PTm n) :
    Γ ⊢[PRAAx] power d X (m+k) ≐ times d (power d X m) (power d X k) := by
  ipra_induct k using [subst_power,subst_times]
  · ipra_rw [LeanProofs.IPRA.add_zero] using [subst_power]
    refine of_exact Γ d (reduce_power d X m) (reduce_product _ _ _ _) ?_
    change ofVector Γ d (power d X m) = ofVector Γ d (power d X m) * ofVector Γ d (power d X zero)
    rw [of_power_zero, _root_.mul_one]
  · ipra_step [ih] using [subst_power,subst_times]
    ipra_rw [add_succ,power_succ,power_succ,ih] using [subst_power,subst_times]
    exact cyclic_product_assoc _ _ _ _

theorem of_power_add (Γ : List (Fm PTm n)) (d X m k : PTm n) :
    ofVector Γ d (power d X (m+k)) = ofVector Γ d (power d X m) * ofVector Γ d (power d X k) :=
  of_congr Γ d (power_add d X m k)

#print axioms power_zero
#print axioms power_succ
#print axioms reduce_power
#print axioms of_power_zero
#print axioms of_power_succ
#print axioms power_add
#print axioms of_power_add

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
