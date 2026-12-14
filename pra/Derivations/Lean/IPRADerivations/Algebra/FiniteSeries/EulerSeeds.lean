import IPRADerivations.Algebra.FiniteSeries.LogResidual
import IPRADerivations.Algebra.FiniteSeries.SeedProjection

/-! # Eliminate the derivative of the residual norm from the seed tests

It suffices to give U for the logarithmic derivative of Y and
verify the negative projected derivative equation for H. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def eulerMatch (p k F R S d L e z g W Y H U : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  let m := pred (pw p e)
  let t := twistExponent p k d g
  primitiveResidue p k F R S z m ⋏
    jetSupport wordMask (pairT d L) q F N W ⋏
    (Y ≐ jetMul q F R S N (wordTwist q F R S d L z t Y) (wordDilation q F d L p W)) ⋏
    jetSupport wordMask (pairT d L) q F N U ⋏
    (jetMul q F R S N U (jetUnit q F R S N) ≐ U) ⋏
    logEuler q F R S d L Y U ⋏
    logEuler q F R S d L H (jetScale q F N (pred q) (degreeClass q F d L m (succ p) U))
omit [Coefficients] in
ipra_subst eulerMatch [pw,subst_wordLength,subst_twistExponent,subst_primitiveResidue,
  subst_jetSupport,subst_jetMul,subst_wordTwist,subst_wordDilation,subst_jetUnit,
  subst_logEuler,subst_jetScale,subst_degreeClass]

def eulerTest (p k F R S d L e z g W Y H : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  let m := pred (pw p e)
  let t := twistExponent p k d g
  jetSupport wordMask (pairT d L) q F N W ⋏
    (Y ≐ jetMul q F R S N (wordTwist q F R S d L z t Y) (wordDilation q F d L p W)) ⋏
    (wordEuler q F d L (jetMul q F R S N (twistNorm q F R S d L z t Y m)
      (jetPower q F R S N H m)) ≐ jetZero q F N)
omit [Coefficients] in
ipra_subst eulerTest [pw,subst_wordLength,subst_twistExponent,subst_jetSupport,subst_jetMul,
  subst_wordTwist,subst_wordDilation,subst_wordEuler,subst_twistNorm,subst_jetPower,subst_jetZero]

variable [ModularCoefficients]

theorem prime_euler_test (p k F R S d L a W Y H U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (ha : Γ ⊢[PRAAx] neg (dvd p a))
    (y : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L Y)
    (h : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L H)
    (tests : Γ ⊢[PRAAx] eulerMatch p k F R S d L one (primeLift p k F R S a) (inverseWeight p a) W Y H U) :
    Γ ⊢[PRAAx] eulerTest p k F R S d L one (primeLift p k F R S a) (inverseWeight p a) W Y H := by
  have data := tests.andE₂.andE₂.andE₂
  have avg := prime_twist_projection p k F R S d L a U hp hk hF hR h3 ha
    tests.andE₁ data.andE₂.andE₁
  exact .andI tests.andE₂.andE₁ (.andI tests.andE₂.andE₂.andE₁
    (log_euler_residual _ _ _ _ _ _ _ _ _ _ _ _ _ (le_trans hp.andE₁ (le_base_pw hk)) hF hR
      y.andE₁ data.andE₁ y.andE₂.andE₁ data.andE₂.andE₂.andE₁ h.andE₁ data.andE₂.andE₂.andE₂ avg))

theorem square_euler_test (p k F R S d L Z g V W Y H U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) (seed : Γ ⊢[PRAAx] inverseNormResidue p k F R S Z g V)
    (y : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L Y)
    (h : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L H)
    (tests : Γ ⊢[PRAAx] eulerMatch p k F R S d L two (coeffLift p k F R S Z) g W Y H U) :
    Γ ⊢[PRAAx] eulerTest p k F R S d L two (coeffLift p k F R S Z) g W Y H := by
  have data := tests.andE₂.andE₂.andE₂
  have avg := square_twist_projection p k F R S d L Z g V U hp hk hF hR hg seed
    tests.andE₁ data.andE₂.andE₁
  exact .andI tests.andE₂.andE₁ (.andI tests.andE₂.andE₂.andE₁
    (log_euler_residual _ _ _ _ _ _ _ _ _ _ _ _ _ (le_trans hp.andE₁ (le_base_pw hk)) hF hR
      y.andE₁ data.andE₁ y.andE₂.andE₁ data.andE₂.andE₂.andE₁ h.andE₁ data.andE₂.andE₂.andE₂ avg))

#print axioms prime_euler_test
#print axioms square_euler_test

end LeanProofs.IPRA.Algebra.FiniteSeries
