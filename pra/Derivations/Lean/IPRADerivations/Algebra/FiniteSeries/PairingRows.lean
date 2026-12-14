import IPRADerivations.Algebra.FiniteSeries.FormPairing
import IPRADerivations.Algebra.FiniteSeries.SumLinear

/-! # Expand the contribution of each linear form by coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def pairingCell : PTm 2 :=
  let x := sndT (var 1)
  let h := fstT (var 1)
  let i := var 0
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let d := fstT (sndT (sndT x))
  let w := sndT (sndT (sndT x))
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (jetPower (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (entry (sndT d) i) (pw (fstT a) (sndT w)))
    (formContribution (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
      (fstT d) (sndT d) (fstT w) (sndT w) h i)

theorem pairing_cell_at (p F R S N t M Z W e h u : PTm n) :
    Γ ⊢[PRAAx] inst2 pairingCell u (pairT h (pairingData p F R S N t M Z W e)) ≐
      jetMul p F R S N (jetPower p F R S N (entry Z u) (pw p e))
        (formContribution p F R S N t M Z W e h u) := by
  ipra_eval [pairingCell,pairingData,subst_jetMul,subst_jetPower,subst_entry,pw,subst_formContribution]

theorem weighted_pair_row [ModularCoefficients] (p F R S N t M Z W e h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] weightedPair p F R S N e (entry W h) (linearForm p F R S N t (entry M h) Z) ≐
      jetSum pairingCell p F N t (pairT h (pairingData p F R S N t M Z W e)) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (jet_mul_scaled _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (linear_frobenius _ _ _ _ _ _ _ _ _ hp hF hR) (.eqRefl _)).eqTrans ?_
  refine jet_sum_mul_right formPowerBody pairingCell _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hu] with [hp,hF,hR,pos] using
    [subst_prime,pw,subst_formData,subst_jetScale,subst_linearForm,subst_entry,subst_pairingData]
  refine (jet_mul_congr _ _ _ _ _ (form_power_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (jet_move_action _ _ _ _ _ _ _ _ hp.andE₁ hF hR).eqTrans ?_
  refine Prf.eqTrans ?_ (pairing_cell_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_act_scale _ _ _ _ _ _ _ _ pos hF)

theorem pairing_rows [ModularCoefficients] (p F R S N t M Z W e m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] formPairing p F R S N t M Z W e m ≐
      nestedSum pairingCell p F N m t (pairingData p F R S N t M Z W e) := by
  refine nested_sum_of_rows pairingBody pairingCell _ _ _ _ _ _ _ ?_
  ipra_enter [_hh] with [hp,hF,hR] using [subst_prime,pw,subst_pairingData]
  exact (pairing_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (weighted_pair_row _ _ _ _ _ _ _ _ _ _ _ hp hF hR)

#print axioms pairing_cell_at
#print axioms weighted_pair_row
#print axioms pairing_rows

end LeanProofs.IPRA.Algebra.FiniteSeries
