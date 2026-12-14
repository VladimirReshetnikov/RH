import IPRADerivations.Algebra.FiniteSeries.ModulusPeriod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRecovery
import IPRADerivations.Foundations.DyadicGain

/-! # Extract a power prime to the residue characteristic

A reduced inverse modulo the period suffices. A bound on the length
can be supplied independently of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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

theorem jet_recover_from_period (q F R S N A m r Q b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (exp : Γ ⊢[PRAAx] m*r ≐ Q*b + one)
    (period : Γ ⊢[PRAAx] jetPower q F R S N A Q ≐ jetUnit q F R S N) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetPower q F R S N A m) r ≐ A := by
  refine (jet_power_power _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_power_congr _ _ _ _ _ (.eqRefl _) exp).eqTrans ?_
  refine (jet_power_add _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  have multiple := (jet_power_power q F R S N A Q b hq hF hR).eqSymm.eqTrans
    ((jet_power_congr _ _ _ _ _ period (.eqRefl _)).eqTrans (jet_unit_power _ _ _ _ _ _ hq hF hR))
  refine (jet_mul_congr _ _ _ _ _ multiple (.eqRefl _)).eqTrans ?_
  exact (jet_power_unit _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_first_power _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF fixed)

variable [ModularCoefficients]

theorem jet_coprime_root (p k F R S N A m t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ht : Γ ⊢[PRAAx] le one t) (endAt : Γ ⊢[PRAAx] le N (pw two t))
    (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S N A (jetUnit (pw p k) F R S N) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S) :
    let P := jetPower (pw p k) F R S N
    Γ ⊢[PRAAx] P (P A m) (recoveryExponent p k t m) ≐ A := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  exact jet_recover_from_period _ _ _ _ _ _ _ _ _ _ hq hF hR fixed
    (recovery_exponent _ _ _ _ hp hk ht hm) (jet_modulus_period _ _ _ _ _ _ _ hq hF hR fixed init endAt)

theorem jet_coprime_power_injective (p k F R S N A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hN : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (hA : Γ ⊢[PRAAx] jetMul (pw p k) F R S N A (jetUnit (pw p k) F R S N) ≐ A)
    (a : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S)
    (hB : Γ ⊢[PRAAx] jetMul (pw p k) F R S N B (jetUnit (pw p k) F R S N) ≐ B)
    (b : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit (pw p k) F R S)
    (eq : Γ ⊢[PRAAx] jetPower (pw p k) F R S N A m ≐ jetPower (pw p k) F R S N B m) :
    Γ ⊢[PRAAx] A ≐ B := by
  have endAt := Foundations.DyadicGain.amplitude_absorb (Γ := Γ) N
  refine (jet_coprime_root _ _ _ _ _ _ _ _ _ hp hk hF hR hN endAt hm hA a).eqSymm.eqTrans ?_
  exact (jet_power_congr _ _ _ _ _ eq (.eqRefl _)).eqTrans
    (jet_coprime_root _ _ _ _ _ _ _ _ _ hp hk hF hR hN endAt hm hB b)

#print axioms jet_recover_from_period
#print axioms jet_coprime_root
#print axioms jet_coprime_power_injective

end LeanProofs.IPRA.Algebra.FiniteSeries
