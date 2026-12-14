import IPRADerivations.Algebra.FiniteSeries.TwistLift
import IPRADerivations.Algebra.FiniteSeries.TwistRoot
import IPRADerivations.Algebra.FiniteSeries.TwistNormFixed
import IPRADerivations.Algebra.FiniteSeries.TwistNormRoot
import IPRADerivations.Algebra.FiniteSeries.UnitSeries

/-! # Recover a degree dilation before descending along a coefficient map

Write Y for the original series, E for the proposed correction and V
for its inverse. Use the computed twist exponent so that only the
order of z, one integral relation and a power comparison are required. -/

set_option autoImplicit false
set_option maxHeartbeats 1840000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (recoveryExponent subst_recoveryExponent recovery_exponent prime_not_dvd_pred_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def twistEquations (p k F R S d L e z g W Y E : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  let m := pred (pw p e)
  let t := twistExponent p k d g
  le one e ⋏ neg (dvd p g) ⋏ (coeffPower q F R S z m ≐ coeffUnit q F R S) ⋏
    jetSupport wordMask (pairT d L) q F N W ⋏
    (Y ≐ jetMul q F R S N (wordTwist q F R S d L z t Y) (wordDilation q F d L p W)) ⋏
    (twistNorm q F R S d L z t Y m ≐ jetPower q F R S N E m)
omit [Coefficients] in
ipra_subst twistEquations [pw,subst_wordLength,subst_twistExponent,subst_coeffPower,subst_coeffUnit,
  subst_jetSupport,subst_jetMul,subst_wordTwist,subst_wordDilation,subst_twistNorm,subst_jetPower,
  dvd,rem,neg]

def twistWitness (p k F R S d L e z g W : PTm n) :=
  let q := pw p k
  let m := pred (pw p e)
  let B := twistProduct q F R S d L z (twistExponent p k d g) W m
  jetPower q F R S (wordLength d L) B (recoveryExponent p k (succ d) m)
omit [Coefficients] in
ipra_subst twistWitness [pw,subst_jetPower,subst_wordLength,subst_twistProduct,subst_twistExponent,
  subst_recoveryExponent]

variable [ModularCoefficients]

theorem dilation_of_twist_equations (p k F R S d L e z g W Y E V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (a : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L Y)
    (b : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L E)
    (v : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L V)
    (cancel : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) V E ≐
      jetUnit (pw p k) F R S (wordLength d L))
    (h : Γ ⊢[PRAAx] twistEquations p k F R S d L e z g W Y E) :
    Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) Y V ≐
      wordDilation (pw p k) F d L p (twistWitness p k F R S d L e z g W) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hm := prime_not_dvd_pred_power p e hp h.andE₁
  have hz := h.andE₂.andE₂.andE₁
  have hw := h.andE₂.andE₂.andE₂
  have norm := hw.andE₂.andE₂
  have cyc := twist_orbit_lift p k F R S d L z g Y e hp hk hF hR a.andE₁
    a.andE₂.andE₁ a.andE₂.andE₂ hz h.andE₂.andE₁
  have inv := twist_norm_root _ _ _ _ _ _ _ _ _ _ _ _ hp hk hF hR hm b.andE₁
    b.andE₂.andE₁ b.andE₂.andE₂ a.andE₁ cyc norm
  have iv := twist_fixed_inverse _ _ _ _ _ _ _ _ _ _ hq hF hR b.andE₁ v.andE₁ v.andE₂.andE₁ inv cancel
  have u := word_unit_series_mul _ _ _ _ _ _ _ _ hq hF hR a v
  exact word_twist_root _ _ _ _ _ _ _ _ _ _ _ _ hp hk hF hR hm u.andE₁ u.andE₂.andE₁ u.andE₂.andE₂ hw.andE₁
    (twist_with_fixed_factor _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR a.andE₁ v.andE₁ hw.andE₂.andE₁ iv)
    (twist_norm_cancel _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR a.andE₁ v.andE₁ iv cancel norm)

#print axioms dilation_of_twist_equations

end LeanProofs.IPRA.Algebra.FiniteSeries
