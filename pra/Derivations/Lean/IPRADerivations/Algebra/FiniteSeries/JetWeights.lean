import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Foundations.SequenceEntries

/-! # Multiply each row of a finite series by its own natural weight

The weight program takes the degree and one parameter. It can
therefore describe a whole table without materializing the weights
first. Each row action commutes with multiplication by a coefficient,
including the power of a rescaling parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetWeightsBody (w : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coeffScale (fstT a) (sndT a) (inst2 w (var 0) (fstT b)) (entry (sndT b) (var 0))

def jetWeights (w : PTm 2) (q F N t X : PTm n) :=
  sequence (jetWeightsBody w) N (pairT (pairT q F) (pairT t X))
omit [Coefficients] in
ipra_subst jetWeights [subst_sequence]

theorem jet_weights_at (w : PTm 2) (q F N t X i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetWeights w q F N t X) i ≐ coeffScale q F (inst2 w i t) (entry X i) := by
  refine (sequence_decode (jetWeightsBody w) hi).eqTrans ?_
  ipra_eval [jetWeightsBody,subst_coeffScale,subst_inst2,subst_entry]
  have unpack := (snd_pair (Γ := Γ) (pairT q F) (pairT t X)).fstE
  change Γ ⊢[PRAAx] coeffScale q F (inst2 w i (fstT (sndT (pairT (pairT q F) (pairT t X))))) _ ≐ _
  ipra_rw [congrInst2 w (.eqRefl i) unpack] using [subst_coeffScale]

theorem jet_weights_congr (w : PTm 2) (q F N t : PTm n) {X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] jetWeights w q F N t X ≐ jetWeights w q F N t Y := by
  ipra_rw [h] using [subst_jetWeights]

theorem jet_weights_zero (w : PTm 2) (q F N t : PTm n) :
    Γ ⊢[PRAAx] jetWeights w q F N t (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetWeights,subst_jetZero]
  refine (jet_weights_at w _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  exact (scalar_right_congr _ _ _ (jet_zero_at _ _ _ _ hi)).eqTrans (scalar_zero_vec _ _ _)

theorem jet_weights_add (w : PTm 2) (q F N t X Y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetWeights w q F N t (jetAdd q F N X Y) ≐
      jetAdd q F N (jetWeights w q F N t X) (jetWeights w q F N t Y) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetWeights,subst_jetAdd]
  refine (jet_weights_at w _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (jet_weights_at w _ _ _ _ _ _ hi).eqSymm (jet_weights_at w _ _ _ _ _ _ hi).eqSymm)

theorem jet_weights_act (w : PTm 2) (q F R S N t a X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetWeights w q F N t (jetAct q F R S N a X) ≐
      jetAct q F R S N a (jetWeights w q F N t X) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_jetWeights,subst_jetAct]
  refine (jet_weights_at w _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_weights_at w _ _ _ _ _ _ hi).eqSymm)

theorem jet_weights_rescale (w : PTm 2) (q F R S N t z X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetWeights w q F N t (jetRescale q F R S N z X) ≐
      jetRescale q F R S N z (jetWeights w q F N t X) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_jetWeights,subst_jetRescale]
  refine (jet_weights_at w _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_rescale_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_weights_at w _ _ _ _ _ _ hi).eqSymm)

private theorem weights_const_row (w : PTm 2) (q F t a i : PTm n) (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one) :
    let x := inst2 constantBody i (constantData q F a)
    Γ ⊢[PRAAx] coeffScale q F (inst2 w i t) x ≐ coeffScale q F one x := by
  dsimp only
  ipra_cases (zero_or_succ i) as [z,s] with [hw]
  · ipra_rw [z,hw] using [subst_coeffScale,subst_inst2]
  · ipra_rw [s,constant_succ,scalar_zero_vec,scalar_zero_vec] using [subst_coeffScale,subst_inst2]

theorem jet_weights_const (w : PTm 2) (q F N t a : PTm n) (hw : Γ ⊢[PRAAx] inst2 w zero t ≐ one) :
    Γ ⊢[PRAAx] jetWeights w q F N t (jetConst q F N a) ≐ jetScale q F N one (jetConst q F N a) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hw] using [subst_jetWeights,subst_jetConst,subst_jetScale,subst_inst2]
  refine (jet_weights_at w _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (sequence_decode constantBody hi)).eqTrans ?_
  exact (weights_const_row w _ _ _ _ _ hw).eqTrans (scalar_right_congr _ _ _ (sequence_decode constantBody hi).eqSymm)

#print axioms subst_jetWeights
#print axioms jet_weights_at
#print axioms jet_weights_congr
#print axioms jet_weights_zero
#print axioms jet_weights_add
#print axioms jet_weights_act
#print axioms jet_weights_rescale
#print axioms jet_weights_const

end LeanProofs.IPRA.Algebra.FiniteSeries
