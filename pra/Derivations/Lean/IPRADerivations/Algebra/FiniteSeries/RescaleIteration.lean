import IPRADerivations.Algebra.FiniteSeries.EvaluationComposition
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.RescaleEvaluation
import IPRADerivations.Foundations.Iteration

/-! # Iterating a rescaling by substitution

If rescaling Y by Z gives g(Y), then rescaling by the ith power of Z
gives the ith iterate of g evaluated at Y. Only Y needs zero constant
term for the composition step. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.TraceInvariant (run run_zero run_succ)
open LeanProofs.IPRA.Foundations.Iteration (subst_run)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_rescale_unit (q F R S N Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetRescale q F R S N (coeffUnit q F R S) Y ≐
      jetAct q F R S N (coeffUnit q F R S) Y := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetRescale,subst_coeffUnit,subst_jetAct,pw]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact mul_pair_congr _ _ _ _ (coeff_unit_power _ _ _ _ _ hq hF hR) (.eqRefl _)

theorem jet_rescale_comp (q F R S N Z W Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetRescale q F R S N (coeffMul q F R S Z W) Y ≐
      jetRescale q F R S N Z (jetRescale q F R S N W Y) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetRescale,subst_coeffMul,pw]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (coeff_power_product _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm

private def rescaleStep : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  evalJet (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (succ (fstT c)) (var 0) (sndT c)

def rescaleIteration (q F R S d g i : PTm n) :=
  run rescaleStep i (indeterminateJet q F R S (succ d)) (productData q F R S d g)
omit [Coefficients] in
ipra_subst rescaleIteration [subst_run,subst_indeterminateJet,subst_productData]

theorem rescale_iteration_zero (q F R S d g : PTm n) :
    Γ ⊢[PRAAx] rescaleIteration q F R S d g zero ≐
      jetMonomial q F (succ d) one (coeffUnit q F R S) :=
  run_zero _ _ _

theorem rescale_iteration_succ (q F R S d g i : PTm n) :
    Γ ⊢[PRAAx] rescaleIteration q F R S d g (succ i) ≐
      evalJet q F R S d (succ d) (rescaleIteration q F R S d g i) g := by
  refine (run_succ rescaleStep i _ _).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 rescaleStep (rescaleIteration q F R S d g i) (productData q F R S d g) ≐ _
  ipra_eval [rescaleStep,productData,subst_evalJet]

theorem rescale_iteration (q F R S d Z Y g i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (act : Γ ⊢[PRAAx] jetRescale q F R S (succ d) Z Y ≐ evalJet q F R S d (succ d) Y g) :
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) (coeffPower q F R S Z i) Y ≐
      evalJet q F R S d (succ d) Y (rescaleIteration q F R S d g i) := by
  ipra_induct i using [subst_jetRescale,subst_coeffPower,subst_evalJet,subst_rescaleIteration]
  · ipra_rw [coeff_power_zero,rescale_iteration_zero] using [subst_jetRescale,subst_evalJet]
    exact (jet_rescale_unit _ _ _ _ _ _ hq hF hR).eqTrans
      (eval_jet_linear_term _ _ _ _ _ _ _ _ hq hF hR hd (unit_square _ _ _ _ hq hF hR)).eqSymm
  · ipra_step [ih] with [hq,hF,hR,low,act] using [subst_jetRescale,subst_coeffPower,
      subst_evalJet,subst_rescaleIteration,subst_jetVanish,pw]
    ipra_rw [coeff_power_succ,jet_rescale_comp _ _ _ _ _ _ _ _ hq hF hR,act,
      jet_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR,ih,rescale_iteration_succ]
      using [subst_jetRescale,subst_evalJet]
    exact (eval_jet_comp_same _ _ _ _ _ _ _ _ hq hF hR low).eqSymm

#print axioms jet_rescale_unit
#print axioms jet_rescale_comp
#print axioms subst_rescaleIteration
#print axioms rescale_iteration_zero
#print axioms rescale_iteration_succ
#print axioms rescale_iteration

end LeanProofs.IPRA.Algebra.FiniteSeries
