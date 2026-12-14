import IPRADerivations.Algebra.FiniteSeries.FilteredCoordinate
import IPRADerivations.Algebra.FiniteSeries.JetDilationEvaluation

/-! # Recover dilation before a change of coordinate

The selected coordinate T has zero constant term. A shifted
rescaling therefore loses just one power of X. Restore this factor
and apply the inverse coordinate program to the given dilation witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_dilation_act (q F R S N p X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetDilation q F N p (jetAct q F R S N X A) ≐
      jetAct q F R S N X (jetDilation q F N p A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_jetDilation,subst_jetAct]
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_dilation_at _ _ _ _ _ _ hi).eqSymm).eqTrans
    (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm

theorem jet_dilation_of_shift_rescale (q F R S N X p T W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N T one)
    (dil : Γ ⊢[PRAAx] shiftRescale q F R S N X T ≐ jetDilation q F N p W) :
    Γ ⊢[PRAAx] jetDilation q F N p (jetAct q F R S N (coeffPower q F R S X one) W) ≐
      jetRescale q F R S N X T := by
  refine (jet_dilation_act _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  refine Prf.eqTrans ?_ (offset_rescale_at_zero _ _ _ _ _ _ _)
  refine Prf.eqTrans ?_ (offset_rescale_extract _ _ _ _ _ _ zero one _ hq hF hR (zero_le _) low).eqSymm
  exact jet_act_congr _ _ _ _ _ (coeff_power_congr _ _ _ _ (.eqRefl _) (monus_zero _).eqSymm) dil.eqSymm

def filteredDilation (q F R S d E X W : PTm n) :=
  evalJet q F R S d (succ d) (jetAct q F R S (succ d) (coeffPower q F R S X one) W)
    (inverseIteration q F R S d (jetScale q F (succ d) one E) d)
omit [Coefficients] in
ipra_subst filteredDilation [subst_evalJet,subst_jetAct,subst_coeffPower,subst_inverseIteration,subst_jetScale]

variable [ModularCoefficients]

theorem filtered_coordinate_dilation (q F R S d I Y E X p W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fix : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Y ≐ Y)
    (hy : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two)
    (change : Γ ⊢[PRAAx] congruencePart q F (succ d) I one Y ≐
      evalJet q F R S d (succ d) Y (coordinateGenerator q F R S d E))
    (dil : Γ ⊢[PRAAx] shiftRescale q F R S (succ d) X (congruencePart q F (succ d) I one Y) ≐
      jetDilation q F (succ d) p W) :
    Γ ⊢[PRAAx] jetDilation q F (succ d) p (filteredDilation q F R S d E X W) ≐
      jetRescale q F R S (succ d) X Y := by
  let T := congruencePart q F (succ d) I one Y
  have low := congruence_part_vanish q F (succ d) I one Y one hy
  have eq := coordinate_generator_inverse q F R S d T Y E hq hF hR hd fix change
  have inv := eval_inverse _ _ _ _ _ _ _ _ hq hF hR hd low
    (congruence_part_action_fixed _ _ _ _ _ _ _ _ _ fix) hy (jet_vanish_scale _ _ _ _ _ _ he) eq
  unfold filteredDilation
  ipra_rw [inv,jet_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR,jet_dilation_eval _ _ _ _ _ _ _ _ _ hq hF hR]
    using [subst_jetRescale]
  exact eval_jet_congr _ _ _ _ _ _ (jet_dilation_of_shift_rescale _ _ _ _ _ _ _ _ _ hq hF hR low dil) (.eqRefl _)

#print axioms jet_dilation_act
#print axioms jet_dilation_of_shift_rescale
#print axioms subst_filteredDilation
#print axioms filtered_coordinate_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
