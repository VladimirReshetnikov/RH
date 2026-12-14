import IPRADerivations.Algebra.FiniteSeries.TwistFactor

/-! # Extract a correction from a dilated residual norm

If the product N(Y) H^m is a dilation, so is (Y H)^m. When m is
prime to p the explicit inverse exponent gives a dilation witness
for the normalized series Y H itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (recoveryExponent)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_correction_power (q F R S d L z s p Y H W C m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hY : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Y)
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) W)
    (fixedY : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) Y (jetUnit q F R S (wordLength d L)) ≐ Y)
    (step : Γ ⊢[PRAAx] Y ≐ jetMul q F R S (wordLength d L)
      (wordTwist q F R S d L z s Y) (wordDilation q F d L p W))
    (hC : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) C)
    (eq : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L)
      (twistNorm q F R S d L z s Y m) (jetPower q F R S (wordLength d L) H m) ≐
      wordDilation q F d L p C) :
    let N := wordLength d L
    let B := twistProduct q F R S d L z s W m
    let A := jetMul q F R S N C B
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N A ⋏
      (jetPower q F R S N (jetMul q F R S N Y H) m ≐ wordDilation q F d L p A) := by
  have facts := twist_factor_power q F R S d L z s p Y H W m hq hF hR hY hW fixedY step
  refine .andI (jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) hC facts.andE₁) ?_
  refine facts.andE₂.eqTrans ((jet_mul_congr _ _ _ _ _ eq (.eqRefl _)).eqTrans ?_)
  exact (word_dilation_mul _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF hC facts.andE₁).eqSymm

variable [ModularCoefficients]

theorem twist_correction_root (p k F R S d L z s Y H W C m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (hY : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Y)
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) W)
    (fixedY : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) Y (jetUnit (pw p k) F R S (wordLength d L)) ≐ Y)
    (step : Γ ⊢[PRAAx] Y ≐ jetMul (pw p k) F R S (wordLength d L)
      (wordTwist (pw p k) F R S d L z s Y) (wordDilation (pw p k) F d L p W))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (jetMul (pw p k) F R S (wordLength d L) Y H))
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L)
      (jetMul (pw p k) F R S (wordLength d L) Y H) (jetUnit (pw p k) F R S (wordLength d L)) ≐
      jetMul (pw p k) F R S (wordLength d L) Y H)
    (init : Γ ⊢[PRAAx] entry (jetMul (pw p k) F R S (wordLength d L) Y H) zero ≐ coeffUnit (pw p k) F R S)
    (hC : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) C)
    (eq : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L)
      (twistNorm (pw p k) F R S d L z s Y m) (jetPower (pw p k) F R S (wordLength d L) H m) ≐
      wordDilation (pw p k) F d L p C) :
    let q := pw p k
    let N := wordLength d L
    let B := twistProduct q F R S d L z s W m
    let r := recoveryExponent p k (succ d) m
    Γ ⊢[PRAAx] jetMul q F R S N Y H ≐ wordDilation q F d L p
      (jetPower q F R S N (jetMul q F R S N C B) r) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have facts := twist_correction_power (pw p k) F R S d L z s p Y H W C m
    hq hF hR hY hW fixedY step hC eq
  exact word_dilation_root _ _ _ _ _ _ _ _ _ _ _ hp hk hF hR (Common.one_le_succ d)
    (Foundations.DyadicGain.amplitude_absorb (succ d)) hm supp fixed init facts.andE₁ facts.andE₂

#print axioms twist_correction_power
#print axioms twist_correction_root

end LeanProofs.IPRA.Algebra.FiniteSeries
