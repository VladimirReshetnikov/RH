import IPRADerivations.Algebra.DividedPowers.TableChainRule
import IPRADerivations.Algebra.FiniteSeries.JetEuler
import IPRADerivations.Algebra.FiniteSeries.EvaluationFixed
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.MonomialShift

/-! # Euler velocity of an ordinary jet

A velocity identity for the ordinary derivative at precision d gives
an Euler identity at precision d + 1. Multiplication by the indeterminate
shifts each row up one place and restores the missing constant row. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_euler_velocity (q F R S d p T V : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (fixed : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) V ≐ V)
    (slope : Γ ⊢[PRAAx] polyDerivative q F d T ≐ jetScale q F d p V) :
    Γ ⊢[PRAAx] jetEuler q F (succ d) T ≐
      jetScale q F (succ d) p (jetMul q F R S (succ d) (indeterminateJet q F R S (succ d)) V) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,fixed,slope] using [subst_jetEuler,subst_jetScale,subst_jetMul,
    subst_indeterminateJet,subst_jetAct,subst_coeffUnit,subst_polyDerivative]
  refine (jet_euler_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [hi,hq,fixed,slope]
  · have early := lt_congr z.eqSymm (.eqRefl one) (le_refl one)
    refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (jet_monomial_mul_before _ _ _ _ _ _ _ _ _ hi early)).eqSymm
    refine Prf.eqTrans ?_ (scalar_zero_vec _ _ _).eqSymm
    exact ModularCoefficients.coeff_scale_dvd _ _ _ _ hq ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _))
  · have next := lt_congr s (.eqRefl _) hi
    have live := Common.le_of_lt_succ next
    ipra_rw [s] using [subst_coeffScale,subst_entry]
    refine (poly_derivative_at _ _ _ _ _ live).eqSymm.eqTrans ?_
    refine (entry_congr slope (.eqRefl _)).eqTrans ((jet_scale_at _ _ _ _ _ _ live).eqTrans ?_)
    refine scalar_right_congr _ _ _ (Prf.eqSymm ?_)
    refine (jet_monomial_mul_at _ _ _ _ _ _ _ _ _ hq next (Common.one_le_succ _)).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) (entry_congr (.eqRefl _)
      ((succ_monus_succ _ _).eqTrans (monus_zero _)))).eqTrans ?_
    have below := lt_of_lt_of_le live (le_succ_self (Syn.shift d))
    exact (jet_act_at _ _ _ _ _ _ _ _ below).eqSymm.eqTrans (entry_congr fixed (.eqRefl _))

theorem jet_euler_eval_velocity (q F R S d p T B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (slope : Γ ⊢[PRAAx] polyDerivative q F d T ≐ jetScale q F d p (evalJet q F R S d (succ d) T B)) :
    Γ ⊢[PRAAx] jetEuler q F (succ d) T ≐ jetScale q F (succ d) p
      (jetMul q F R S (succ d) (indeterminateJet q F R S (succ d)) (evalJet q F R S d (succ d) T B)) :=
  jet_euler_velocity _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)
    (eval_jet_fixed _ _ _ _ _ _ _ _ hq hF hR) slope

#print axioms jet_euler_velocity
#print axioms jet_euler_eval_velocity

end LeanProofs.IPRA.Algebra.DividedPowers
