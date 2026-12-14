import IPRADerivations.Algebra.FiniteSeries.ShiftRescaleEvaluation
import IPRADerivations.Algebra.FiniteSeries.EvaluationMonomial
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Split the linear term of a rescaled functional equation

Transport T(Pz) = g(T(z)) through shifted rescaling. If the new
outer series plus P E equals P z, then A, the shifted rescaling of T,
satisfies P A = P E(A) + A(Pz). No invertibility of P is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem offset_rescale_unit_action (q F R S N X a T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let A := offsetRescale q F R S N X a T
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ A := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetAct,subst_offsetRescale,subst_coeffUnit,pw]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (offset_rescale_at _ _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
    (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm

theorem offset_rescale_first_power (q F R S N X a T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let A := offsetRescale q F R S N X a T
    Γ ⊢[PRAAx] jetPower q F R S N A one ≐ A := by
  refine (jet_power_succ _ _ _ _ _ _ zero).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (jet_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (jet_const_mul _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (offset_rescale_unit_action _ _ _ _ _ _ _ _ hq hF hR)

theorem shift_rescale_split (q F R S d X P T g E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S (succ d) P T ≐ evalJet q F R S d (succ d) T g)
    (split : Γ ⊢[PRAAx] jetMonomial q F (succ d) one P ≐ jetAdd q F (succ d)
      (jetAct q F R S (succ d) P E) (shiftRescale q F R S (succ d) X g)) :
    let N := succ d
    let A := shiftRescale q F R S N X T
    Γ ⊢[PRAAx] jetAct q F R S N P A ≐ jetAdd q F N
      (jetAct q F R S N P (evalJet q F R S d N A E)) (jetRescale q F R S N P A) := by
  intro N A
  have pos := le_trans Common.one_le_two hq
  have start := offset_rescale_vanish q F R S N X one T one low
  have cut := le_congr (.eqRefl _) (one_mul (succ d)).eqSymm (le_refl (Γ := Γ) _)
  have lin := (eval_jet_monomial q F R S d N A one P one hq hF hR start cut).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl P) (offset_rescale_first_power _ _ _ _ _ _ _ _ hq hF hR))
  refine lin.eqSymm.eqTrans ((eval_jet_congr _ _ _ _ _ _ (.eqRefl _) split).eqTrans ?_)
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans ?_
  exact jet_add_congr _ _ _ (eval_jet_act _ _ _ _ _ _ _ _ _ hq hF hR)
    (shift_rescale_equation _ _ _ _ _ _ _ _ _ _ hq hF hR low eq).eqSymm

#print axioms offset_rescale_unit_action
#print axioms offset_rescale_first_power
#print axioms shift_rescale_split

end LeanProofs.IPRA.Algebra.FiniteSeries
