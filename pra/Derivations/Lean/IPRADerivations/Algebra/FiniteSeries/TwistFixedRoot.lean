import IPRADerivations.Algebra.FiniteSeries.TwistInverse
import IPRADerivations.Algebra.FiniteSeries.WordPeriod

/-! # Recover invariance from the invariance of a coprime power

A normalized series is a power of its m-th power when p does
not divide m. A twist that fixes this power fixes the series. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (recoveryExponent subst_recoveryExponent recovery_exponent prime_not_dvd_pred_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_fixed_power (q F R S d L z s A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (inv : Γ ⊢[PRAAx] wordTwist q F R S d L z s A ≐ A) :
    let B := jetPower q F R S (wordLength d L) A m
    Γ ⊢[PRAAx] wordTwist q F R S d L z s B ≐ B := by
  dsimp only
  ipra_induct m using [subst_wordTwist,subst_wordLength,subst_jetPower]
  · refine (word_twist_congr _ _ _ _ _ _ _ _ (jet_power_zero _ _ _ _ _ _)).eqTrans ?_
    exact (word_twist_unit _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_power_zero _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq,hF,hR,hA,inv] using [subst_wordTwist,subst_jetSupport,
      subst_wordLength,subst_jetPower,pw]
    refine (word_twist_congr _ _ _ _ _ _ _ _ (jet_power_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine (word_twist_mul _ _ _ _ _ _ _ _ _ _ hq hF hR ?_ hA).eqTrans
      ((jet_mul_congr _ _ _ _ _ ih inv).eqTrans (jet_power_succ _ _ _ _ _ _ _).eqSymm)
    exact jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) hA

variable [ModularCoefficients]

theorem twist_fixed_of_power (p k F R S d L z s A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A (jetUnit (pw p k) F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S)
    (inv : Γ ⊢[PRAAx] wordTwist (pw p k) F R S d L z s (jetPower (pw p k) F R S (wordLength d L) A m) ≐
      jetPower (pw p k) F R S (wordLength d L) A m) :
    Γ ⊢[PRAAx] wordTwist (pw p k) F R S d L z s A ≐ A := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have root := word_coprime_root p k F R S d L A m (succ d) hp hk hF hR (Common.one_le_succ d)
    (Foundations.DyadicGain.amplitude_absorb (succ d)) hm supp fixed init
  refine (word_twist_congr _ _ _ _ _ _ _ _ root.eqSymm).eqTrans (Prf.eqTrans ?_ root)
  exact twist_fixed_power _ _ _ _ _ _ _ _ _ _ hq hF hR
    (jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp) inv

#print axioms twist_fixed_power
#print axioms twist_fixed_of_power

end LeanProofs.IPRA.Algebra.FiniteSeries
