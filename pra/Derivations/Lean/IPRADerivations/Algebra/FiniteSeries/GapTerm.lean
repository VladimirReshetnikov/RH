import IPRADerivations.Algebra.FiniteSeries.FormPairing
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScale

/-! # A single Frobenius gap evaluated on a series -/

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

/-- A coefficient C at degree (p^e + 1)p^j. -/
def gapTerm (p F R S N A e j C : PTm n) :=
  jetAct p F R S N C (jetPower p F R S N A ((pw p e + one)*pw p j))
omit [Coefficients] in
ipra_subst gapTerm [subst_jetAct,subst_jetPower,pw]

theorem gap_product (p F R S N A e j C : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    let P := jetPower p F R S N
    Γ ⊢[PRAAx] jetAct p F R S N C (P (jetMul p F R S N (P A (pw p e)) A) (pw p j)) ≐
      gapTerm p F R S N A e j C := by
  refine jet_act_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_power_congr _ _ _ _ _ (jet_power_succ _ _ _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans ?_
  refine (jet_power_power _ _ _ _ _ _ _ _ hp hF hR).eqTrans ?_
  ipra_rw [succ_eq_add_one] using [subst_jetPower]

theorem gap_multiplicity [ModularCoefficients] (p F R S N A e j C a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] jetAct p F R S N C (jetPower p F R S N (weightedPair p F R S N e a A) (pw p j)) ≐
      jetScale p F N a (gapTerm p F R S N A e j C) := by
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_frobenius_scale _ _ _ _ _ _ _ _ hp hF hR)).eqTrans ?_
  refine (jet_act_scale _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) hF).eqTrans ?_
  exact jet_scale_congr _ _ _ (.eqRefl _) (gap_product _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR)

#print axioms gap_product
#print axioms gap_multiplicity

end LeanProofs.IPRA.Algebra.FiniteSeries
