import IPRADerivations.Algebra.FiniteSeries.TwistProjection
import IPRADerivations.Algebra.FiniteSeries.TwistSeeds
import IPRADerivations.Algebra.FiniteSeries.SeparationLift

/-! # Extract the degrees p+1 from a scalar or inverse norm seed

The generator test uses approximate inverses of 1 − z^i modulo p.
The rescaling and exponent use the same lifts as the twist equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def primitiveResidue (p k F R S Z m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ zero) ⟶
    separationError (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (coeffPower (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F) (Syn.shift R)
        (Syn.shift S) (Syn.shift Z) (var 0)))
omit [Coefficients] in
ipra_subst primitiveResidue [subst_separationError,subst_coeffPower,pw,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
theorem character_order_pos (p e : PTm n) (hp : Γ ⊢[PRAAx] le two p) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le one (pred (pw p e)) := by
  have h := le_trans hp (le_base_pw he)
  exact Common.le_of_lt_succ (le_congr (.eqRefl _) (Euler.N_pos h) h)

variable [ModularCoefficients]

theorem prime_twist_projection (p k F R S d L a A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (ha : Γ ⊢[PRAAx] neg (dvd p a))
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (primeLift p k F R S a) (pred (pw p one)))
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A
      (jetUnit (pw p k) F R S (wordLength d L)) ≐ A) :
    let q := pw p k
    let m := pred (pw p one)
    Γ ⊢[PRAAx] twistSum q F R S d L (primeLift p k F R S a) (twistExponent p k d (inverseWeight p a)) A m ≐
      jetScale q F (wordLength d L) m (degreeClass q F d L m (succ p) A) := by
  have period := prime_lift_period p k F R S a one hp hk hF hR ha
  exact twist_projection _ _ _ _ _ _ _ _ _ _ _ (le_trans hp.andE₁ (le_base_pw hk)) hF hR
    (character_order_pos p one hp.andE₁ (le_refl _))
    (separated_powers_of_errors _ _ _ _ _ _ _ hp.andE₁ hk hF hR period gen)
    (prime_lift_character p k F R S a d hp hk hF hR h3 ha) fixed

theorem square_twist_projection (p k F R S d L Z g V A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) (seed : Γ ⊢[PRAAx] inverseNormResidue p k F R S Z g V)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffLift p k F R S Z) (pred (pw p two)))
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A
      (jetUnit (pw p k) F R S (wordLength d L)) ≐ A) :
    let q := pw p k
    let m := pred (pw p two)
    Γ ⊢[PRAAx] twistSum q F R S d L (coeffLift p k F R S Z) (twistExponent p k d g) A m ≐
      jetScale q F (wordLength d L) m (degreeClass q F d L m (succ p) A) := by
  have period := coeff_lift_square_period p k F R S Z g V hp hk hF hR hg seed
  exact twist_projection _ _ _ _ _ _ _ _ _ _ _ (le_trans hp.andE₁ (le_base_pw hk)) hF hR
    (character_order_pos p two hp.andE₁ Common.one_le_two)
    (separated_powers_of_errors _ _ _ _ _ _ _ hp.andE₁ hk hF hR period gen)
    (coeff_lift_character p k F R S Z g V d hp hk hF hR hg seed) fixed

#print axioms character_order_pos
#print axioms prime_twist_projection
#print axioms square_twist_projection

end LeanProofs.IPRA.Algebra.FiniteSeries
