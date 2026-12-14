import IPRADerivations.Algebra.FiniteSeries.LinearForm
import IPRADerivations.Algebra.FiniteSeries.FrobeniusSumIterate

/-! # Iterated Frobenius of a linear combination -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def formPowerBody : PTm 2 :=
  let x := sndT (var 1)
  let u := fstT (fstT x)
  let v := sndT (fstT x)
  let w := sndT x
  let i := var 0
  let k := pw (fstT u) (fstT (var 1))
  jetAct (fstT u) (sndT u) (fstT v) (sndT v) (fstT w)
    (coeffPower (fstT u) (sndT u) (fstT v) (sndT v) (entry (fstT (sndT w)) i) k)
    (jetPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (entry (sndT (sndT w)) i) k)

theorem form_power_at (p F R S N A Z e i : PTm n) :
    Γ ⊢[PRAAx] inst2 formPowerBody i (pairT e (formData p F R S N A Z)) ≐
      jetAct p F R S N (coeffPower p F R S (entry A i) (pw p e))
        (jetPower p F R S N (entry Z i) (pw p e)) := by
  ipra_eval [formPowerBody,formData,subst_jetAct,subst_coeffPower,subst_jetPower,subst_entry,pw]

theorem linear_frobenius [ModularCoefficients] (p F R S N t A Z e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetPower p F R S N (linearForm p F R S N t A Z) (pw p e) ≐
      jetSum formPowerBody p F N t (pairT e (formData p F R S N A Z)) := by
  refine jet_frobenius_sum_iterate formBody formPowerBody _ _ _ _ _ _ _ _ e hp hF hR ?_
  ipra_enter [_hi] with [hp,hF,hR] using [subst_prime,subst_formData,pw]
  refine (jet_power_congr _ _ _ _ _ (form_at _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (jet_act_power _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans
    (form_power_at _ _ _ _ _ _ _ _ _).eqSymm

#print axioms form_power_at
#print axioms linear_frobenius

end LeanProofs.IPRA.Algebra.FiniteSeries
