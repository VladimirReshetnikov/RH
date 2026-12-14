import IPRADerivations.Algebra.FiniteSeries.TwistEquations
import IPRADerivations.Algebra.FiniteSeries.PrimeCharacter
import IPRADerivations.Algebra.FiniteSeries.LiftCharacter

/-! # Check a twist from a scalar or an inverse norm residue

The remaining tests are the single factor relation and the norm
comparison. Both use the same computed rescaling and exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (teichmullerPower subst_teichmullerPower teichmuller_period teichmuller_character
  prime_not_dvd_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def twistMatch (p k F R S d L e z g W Y E : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  let m := pred (pw p e)
  let t := twistExponent p k d g
  jetSupport wordMask (pairT d L) q F N W ⋏
    (Y ≐ jetMul q F R S N (wordTwist q F R S d L z t Y) (wordDilation q F d L p W)) ⋏
    (twistNorm q F R S d L z t Y m ≐ jetPower q F R S N E m)
omit [Coefficients] in
ipra_subst twistMatch [pw,subst_wordLength,subst_twistExponent,subst_jetSupport,subst_jetMul,
  subst_wordTwist,subst_wordDilation,subst_twistNorm,subst_jetPower]

def inverseNormResidue (p k F R S Z g V : PTm n) :=
  let q := pw p k
  coeffMul q F R S (coeffPower q F R S Z (succ p)) (coeffScalar q F R S g) ≐
    coeffAdd q F (coeffUnit q F R S) (coeffScale q F p V)
omit [Coefficients] in
ipra_subst inverseNormResidue [pw,subst_coeffMul,subst_coeffPower,subst_coeffScalar,subst_coeffUnit,
  subst_coeffAdd,subst_coeffScale]

variable [ModularCoefficients]

theorem prime_twist_equations (p k F R S d L a W Y E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] neg (dvd p a))
    (tests : Γ ⊢[PRAAx] twistMatch p k F R S d L one
      (primeLift p k F R S a) (inverseWeight p a) W Y E) :
    Γ ⊢[PRAAx] twistEquations p k F R S d L one
      (primeLift p k F R S a) (inverseWeight p a) W Y E :=
  .andI (le_refl _) (.andI (prime_not_dvd_power _ _ _ hp ha)
    (.andI (prime_lift_period _ _ _ _ _ _ _ hp hk hF hR ha) tests))

theorem square_twist_equations (p k F R S d L Z g V W Y E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hg : Γ ⊢[PRAAx] neg (dvd p g))
    (seed : Γ ⊢[PRAAx] inverseNormResidue p k F R S Z g V)
    (tests : Γ ⊢[PRAAx] twistMatch p k F R S d L two (coeffLift p k F R S Z) g W Y E) :
    Γ ⊢[PRAAx] twistEquations p k F R S d L two (coeffLift p k F R S Z) g W Y E :=
  .andI Common.one_le_two (.andI hg
    (.andI (coeff_lift_square_period _ _ _ _ _ _ _ _ hp hk hF hR hg seed) tests))

#print axioms prime_twist_equations
#print axioms square_twist_equations

end LeanProofs.IPRA.Algebra.FiniteSeries
