import IPRADerivations.Algebra.FiniteSeries.JetWeightsMap

/-! # Dilation under a change of coefficients

A homomorphism need only preserve addition, multiplication, zero and
the unit. For an arbitrary witness W normalize its rows before mapping.
The dilated result can be read directly if the unit fixes it. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
theorem jet_weights_dilation (q F N p W : PTm n) :
    Γ ⊢[PRAAx] jetWeights (pw (var 1) (var 0)) q F N p W ≐ jetDilation q F N p W := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetWeights,subst_jetDilation]
  refine (jet_weights_at _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_dilation_at _ _ _ _ _ _ hi).eqSymm)
  ipra_eval [pw,subst_coeffScale]

omit [ModularCoefficients] in
theorem jet_map_dilation_of_scale (f : PTm 2) (Q D q J x N p W : PTm n)
    (scal : Γ ⊢[PRAAx] homNatScale f Q D q J x) :
    Γ ⊢[PRAAx] jetMap f N x (jetDilation Q D N p W) ≐ jetDilation q J N p (jetMap f N x W) :=
  (jet_map_congr f _ _ (jet_weights_dilation _ _ _ _ _).eqSymm).eqTrans
    ((jet_map_weights f _ Q D q J x N p W scal).eqTrans (jet_weights_dilation _ _ _ _ _))

theorem jet_map_dilation (f : PTm 2) (Q D R S q J r s x N p W : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x)
    (fixed : Γ ⊢[PRAAx] jetAct Q D R S N (coeffUnit Q D R S) W ≐ W) :
    Γ ⊢[PRAAx] jetMap f N x (jetDilation Q D N p W) ≐ jetDilation q J N p (jetMap f N x W) :=
  (jet_map_congr f _ _ (jet_weights_dilation _ _ _ _ _).eqSymm).eqTrans
    ((jet_map_weights_of_fixed f _ Q D R S q J r s x N p W hQ hq hom fixed).eqTrans
      (jet_weights_dilation _ _ _ _ _))

theorem coeff_map_scale_normalized (f : PTm 2) (Q D R S q J r s x m A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] coeffScale q J one (inst2 f (coeffScale Q D m A) x) ≐
      coeffScale q J m (inst2 f (coeffScale Q D one A) x) := by
  ipra_induct m using [subst_coeffScale,subst_inst2]
  · refine (scalar_right_congr _ _ _ ((congrInst2 f
      (ModularCoefficients.coeff_scale_dvd _ _ _ _ hQ (rem_zero _)) (.eqRefl _)).eqTrans hom.andE₁)).eqTrans ?_
    exact (scalar_zero_vec _ _ _).eqTrans (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _)).eqSymm
  · ipra_step [ih] with [hQ,hq,hom] using [subst_coeffScale,subst_inst2,subst_coeffHom]
    refine (scalar_right_congr _ _ _ ((congrInst2 f (coeff_scale_succ _ _ _ _ hQ) (.eqRefl _)).eqTrans
      (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ hom))).eqTrans ?_
    refine (scalar_sum_vec _ _ _ _ _ hq).eqTrans ?_
    exact (sum_congr _ _ ih (.eqRefl _)).eqTrans (coeff_scale_succ _ _ _ _ hq).eqSymm

theorem jet_map_dilation_normalized (f : PTm 2) (Q D R S q J r s x N p W : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] jetScale q J N one (jetMap f N x (jetDilation Q D N p W)) ≐
      jetDilation q J N p (jetMap f N x (jetScale Q D N one W)) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hQ,hq,hom] using [subst_coeffHom,subst_jetMap,subst_jetDilation,subst_jetScale]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_dilation_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ ((jet_map_at f _ _ _ _ hi).eqTrans
    (congrInst2 f (jet_dilation_at _ _ _ _ _ _ hi) (.eqRefl _)))).eqTrans ?_
  refine (coeff_map_scale_normalized f _ _ _ _ _ _ _ _ _ _ _ hQ hq hom).eqTrans ?_
  exact scalar_right_congr _ _ _ ((jet_map_at f _ _ _ _ hi).eqTrans
    (congrInst2 f (jet_scale_at _ _ _ _ _ _ hi) (.eqRefl _))).eqSymm

theorem jet_map_dilation_eq (f : PTm 2) (Q D R S q J r s x N p W Y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x)
    (fixed : Γ ⊢[PRAAx] jetAct Q D R S N (coeffUnit Q D R S) Y ≐ Y)
    (dil : Γ ⊢[PRAAx] jetDilation Q D N p W ≐ Y) :
    Γ ⊢[PRAAx] jetDilation q J N p (jetMap f N x (jetScale Q D N one W)) ≐ jetMap f N x Y := by
  have mapped := jet_map_action_fixed f _ _ _ _ _ _ _ _ _ _ _ hom fixed
  refine (jet_map_dilation_normalized f _ _ _ _ _ _ _ _ _ _ _ _ hQ hq hom).eqSymm.eqTrans ?_
  refine (jet_scale_congr _ _ _ (.eqRefl _) ((jet_map_congr f _ _ dil).eqTrans mapped.eqSymm)).eqTrans ?_
  exact (jet_one_act _ _ _ _ _ _ _ hq).eqTrans mapped

#print axioms jet_weights_dilation
#print axioms jet_map_dilation_of_scale
#print axioms jet_map_dilation
#print axioms coeff_map_scale_normalized
#print axioms jet_map_dilation_normalized
#print axioms jet_map_dilation_eq

end LeanProofs.IPRA.Algebra.FiniteSeries
