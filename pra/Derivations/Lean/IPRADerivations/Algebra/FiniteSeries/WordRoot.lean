import IPRADerivations.Algebra.FiniteSeries.WordPeriod
import IPRADerivations.Algebra.FiniteSeries.WordFamilyDilation

/-! # Extract coprime powers in the image of degree dilation

Given a dilation witness for the power, raise that witness to the
reduced inverse exponent. Multiplicativity and the order estimate
recover the original series at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (recoveryExponent subst_recoveryExponent recovery_exponent prime_not_dvd_pred_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem word_dilation_root (p k F R S d L A B m t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ht : Γ ⊢[PRAAx] le one t) (cut : Γ ⊢[PRAAx] lt d (pw two t)) (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A (jetUnit (pw p k) F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (eq : Γ ⊢[PRAAx] jetPower (pw p k) F R S (wordLength d L) A m ≐ wordDilation (pw p k) F d L p B) :
    let q := pw p k
    let r := recoveryExponent p k t m
    Γ ⊢[PRAAx] A ≐ wordDilation q F d L p (jetPower q F R S (wordLength d L) B r) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine (word_coprime_root _ _ _ _ _ _ _ _ _ _ hp hk hF hR ht cut hm supp fixed init).eqSymm.eqTrans ?_
  exact (jet_power_congr _ _ _ _ _ eq (.eqRefl _)).eqTrans
    (word_dilation_power _ _ _ _ _ _ _ _ _ hq hF hR hB).eqSymm

theorem word_dilation_family_root (g : PTm 2) (p k F R S d L A m H x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A (jetUnit (pw p k) F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S)
    (eq : Γ ⊢[PRAAx] jetPower (pw p k) F R S (wordLength d L) A m ≐
      dilatedFamily g (pw p k) F R S d L p H x) :
    let q := pw p k
    let B := packedFamily g q F R S d L H x
    let r := recoveryExponent p k (succ d) m
    Γ ⊢[PRAAx] A ≐ wordDilation q F d L p (jetPower q F R S (wordLength d L) B r) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine word_dilation_root _ _ _ _ _ _ _ _ _ _ _ hp hk hF hR (Common.one_le_succ _) ?_
    hm supp fixed init (packed_family_support _ _ _ _ _ _ _ _ _) ?_
  · exact Foundations.DyadicGain.amplitude_absorb (succ d)
  · exact eq.eqTrans (word_dilation_family _ _ _ _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms word_dilation_root
#print axioms word_dilation_family_root

end LeanProofs.IPRA.Algebra.FiniteSeries
