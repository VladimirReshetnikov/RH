import IPRADerivations.Algebra.FiniteSeries.RamifiedLogSums
import IPRADerivations.Algebra.FiniteSeries.JetEulerPower
import IPRADerivations.Algebra.FiniteSeries.JetEulerRectangle
import IPRADerivations.Algebra.FiniteSeries.FactorActions
import IPRADerivations.Algebra.FiniteSeries.PowerComposition
import IPRADerivations.Algebra.FiniteSeries.JetDilationSum

/-! # Euler derivative and dilation of the ramified outer sum

At degree 2+(r+s)I differentiation leaves degrees 1+rI and
sI. The quotient and remainder of the flattened index recover
exactly the two singly indexed sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_euler_factor [ModularCoefficients] (q F R S N Y A B C i j k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (degree : Γ ⊢[PRAAx] k ≐ succ (i+j))
    (row : Γ ⊢[PRAAx] coeffScale q F k C ≐ coeffMul q F R S A B) :
    let E := jetEuler q F N
    let mul := jetMul q F R S N
    let term a e := jetAct q F R S N a (jetPower q F R S N Y e)
    Γ ⊢[PRAAx] E (term C k) ≐ mul (mul (term A i) (term B j)) (E Y) := by
  have c : Γ ⊢[PRAAx] coeffScale q F (succ (i+j)) C ≐ coeffMul q F R S A B := by
    ipra_rw [degree] at row using [subst_coeffScale]
    exact row
  refine (jet_euler_congr _ _ _ (jet_act_congr _ _ _ _ _ (.eqRefl _)
    (jet_power_congr _ _ _ _ _ (.eqRefl _) degree))).eqTrans ?_
  refine (jet_euler_monomial _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)
  exact (jet_act_congr _ _ _ _ _ c (jet_power_add _ _ _ _ _ _ _ _ hq hF hR)).eqTrans
    (jet_factor_action _ _ _ _ _ _ _ _ _ hq hF hR)

theorem ramified_outer_dilation (p h F R S N d ρ U V Y χ ω t : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p h)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F)) :
    let D := jetDilation (pw p h) F N t
    Γ ⊢[PRAAx] D (ramifiedOuterSum p h F R S N d ρ U V Y χ ω) ≐
      ramifiedOuterSum p h F R S N d ρ U V (D Y) χ ω := by
  refine jet_dilation_sum ramifiedOuterBody ramifiedOuterBody _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR] using [pw,subst_ramifiedOuterData,subst_jetDilation,subst_inst2]
  refine (jet_dilation_congr _ _ _ _ (ramified_outer_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (ramified_outer_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  exact jet_dilation_monomial_power _ _ _ _ _ _ _ _ _ hq hF hR

variable [ModularCoefficients]

theorem ramified_outer_term_euler (p h F R S N ρ U V Y χ ω r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U) :
    let E := jetEuler (pw p h) F N
    let mul := jetMul (pw p h) F R S N
    Γ ⊢[PRAAx] E (ramifiedOuterTerm p h F R S N ρ U V Y χ ω r s) ≐
      mul (mul (ramifiedInnerTerm p h F R S N ρ U V Y χ r)
        (ramifiedDifferentialTerm p h F R S N ρ Y ω s)) (E Y) := by
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  refine jet_euler_factor _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
    (ramified_outer_row _ _ _ _ _ _ _ _ _ _ _ _ hp h3 hh hF hR root)
  ipra_ring

theorem ramified_outer_euler (p h F R S N d ρ U V Y χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U) :
    let q := pw p h
    let E := jetEuler q F N
    let mul := jetMul q F R S N
    let A := ramifiedInnerSum p h F R S N d ρ U V Y χ
    let W := ramifiedDifferentialSum p h F R S N d ρ Y ω
    Γ ⊢[PRAAx] E (ramifiedOuterSum p h F R S N d ρ U V Y χ ω) ≐ mul (mul A W) (E Y) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  refine jet_euler_rectangle ramifiedInnerBody ramifiedDifferentialBody ramifiedOuterBody
    _ _ _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hi] with [hp,h3,hh,hF,hR,root] using [subst_prime,pw,subst_jetEuler,subst_coeffPower,
    subst_coeffScale,subst_jetMul,subst_ramifiedSumData,subst_logSumData,subst_ramifiedOuterData,subst_inst2]
  refine (jet_euler_congr _ _ _ (ramified_outer_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (ramified_outer_term_euler _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp h3 hh hF hR root).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _
    (jet_mul_congr _ _ _ _ _ (ramified_inner_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
      (ramified_differential_at _ _ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _)

#print axioms jet_euler_factor
#print axioms ramified_outer_dilation
#print axioms ramified_outer_term_euler
#print axioms ramified_outer_euler

end LeanProofs.IPRA.Algebra.FiniteSeries
