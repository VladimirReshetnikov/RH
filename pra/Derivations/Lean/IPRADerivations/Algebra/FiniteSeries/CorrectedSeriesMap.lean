import IPRADerivations.Algebra.FiniteSeries.CorrectedSeries
import IPRADerivations.Algebra.FiniteSeries.MapIndexDivisibility
import IPRADerivations.Algebra.FiniteSeries.ScaledActionMap

/-! # Map the corrected series before testing index divisibility -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_order_exp (φ : PTm 2) (p k D R S J r s x X N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x) :
    Γ ⊢[PRAAx] jetMap φ N x (orderExp p k D R S X N A m) ≐
      orderExp p k J r s (inst2 φ X x) N (jetMap φ N x A) m := by
  refine jet_map_sum φ orderExpBody orderExpBody _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [_hi] with [hq,hom] using
    [subst_jetMainData,subst_inst2,subst_jetMap,subst_coeffHom,pw]
  ipra_rw [order_exp_at,order_exp_at] using [subst_jetMap]
  exact jet_map_scaled_act_power φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hq hom

theorem jet_map_corrected_series (φ f : PTm 2) (p k D R S J r s x X Z d Y y : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x)
    (scal : Γ ⊢[PRAAx] homNatScale φ (pw p k) D (pw p k) J x)
    (img : Γ ⊢[PRAAx] inst2 φ X x ≐ Z) :
    Γ ⊢[PRAAx] jetMap φ (succ d) x (correctedSeries f p k D R S X d Y y) ≐
      correctedSeries (coeffChain f φ) p k J r s Z d (jetMap φ (succ d) x Y) (pairT y x) := by
  let q := pw p k
  refine (jet_map_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_map_order_exp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hom).eqTrans ?_
  ipra_rw [img] using [subst_orderExp]
  refine order_exp_congr _ _ _ _ _ _ _ _ ?_
  refine (jet_map_weights _ _ _ _ _ _ _ _ _ _ scal).eqTrans ?_
  refine jet_weights_congr _ _ _ _ _ ?_
  refine (jet_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at _ _ _ _ _ _ (pred q) scal)).eqTrans ?_
  exact jet_scale_congr _ _ _ (.eqRefl _) (jet_map_sequence _ _ _ _ _)

#print axioms jet_map_order_exp
#print axioms jet_map_corrected_series

end LeanProofs.IPRA.Algebra.FiniteSeries
