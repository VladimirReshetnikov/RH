import IPRADerivations.Algebra.FiniteSeries.ShiftRescale
import IPRADerivations.Algebra.FiniteSeries.JetRescale

/-! # Transport substitution through shifted rescaling

The degree m term of a substitution gains a factor X^(m−1) after
rescaling its argument. This is exactly the weight on the m-th
coefficient of the outer series. Only the inner series needs to
vanish at zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem offset_rescale_zero (q F R S N X a : PTm n) :
    Γ ⊢[PRAAx] offsetRescale q F R S N X a (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_offsetRescale,subst_jetZero]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_zero_at _ _ _ _ hi)).eqTrans ?_
  exact (empty_product _ _ _ _ _).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm

theorem offset_rescale_add (q F R S N X a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let D := offsetRescale q F R S N X a
    Γ ⊢[PRAAx] D (jetAdd q F N A B) ≐ jetAdd q F N (D A) (D B) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_offsetRescale,subst_jetAdd]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  exact sum_congr _ _ (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm
    (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm

theorem offset_rescale_sum (f g : PTm 2) (q F R S N X a t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      offsetRescale (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift X) (Syn.shift a) (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] offsetRescale q F R S N X a (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  ipra_induct_upto t using [subst_offsetRescale,subst_jetSum]
  · ipra_rw [jet_sum_zero f,jet_sum_zero g] using [subst_offsetRescale]
    exact offset_rescale_zero _ _ _ _ _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_offsetRescale,subst_jetSum]
    ipra_rw [jet_sum_succ f,jet_sum_succ g] using [subst_offsetRescale]
    exact (offset_rescale_add _ _ _ _ _ _ _ _ _ hq).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

private theorem commute_factors (q F R S A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul A (mul B C) ≐ mul B (mul A C) := by
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (.eqRefl _)).eqTrans (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)

theorem offset_rescale_act (q F R S N X a C T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] offsetRescale q F R S N X a (jetAct q F R S N C T) ≐
      jetAct q F R S N C (offsetRescale q F R S N X a T) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_offsetRescale,subst_jetAct,pw]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (commute_factors _ _ _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_
    (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm

theorem shift_rescale_eval (q F R S d N X T g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N T one) :
    Γ ⊢[PRAAx] shiftRescale q F R S N X (evalJet q F R S d N T g) ≐
      evalJet q F R S d N (shiftRescale q F R S N X T) (shiftRescale q F R S (succ d) X g) := by
  apply offset_rescale_sum (taylorBody jetEntry) (taylorBody jetEntry)
    q F R S N X one (succ d) _ _ (le_trans Common.one_le_two hq)
  ipra_enter [hi] with [hq,hF,hR,low] using [subst_taylorData,subst_jetVanish,subst_shiftRescale,pw]
  ipra_rw [taylor_body_at,taylor_body_at] using [subst_offsetRescale]
  refine (offset_rescale_act _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (shift_rescale_power _ _ _ _ _ _ _ _ hq hF hR low)).eqTrans ?_
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _)).eqTrans
    ((jet_entry _ _).eqTrans (shift_rescale_at _ _ _ _ _ _ _ _ hi)).eqSymm

theorem shift_rescale_jet_rescale (q F R S N X P T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] shiftRescale q F R S N X (jetRescale q F R S N P T) ≐
      jetRescale q F R S N P (shiftRescale q F R S N X T) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_shiftRescale,subst_jetRescale,pw]
  refine (shift_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_rescale_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (commute_factors _ _ _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_
    (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (shift_rescale_at _ _ _ _ _ _ _ _ hi).eqSymm

theorem shift_rescale_equation (q F R S d N X P T g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N T one)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S N P T ≐ evalJet q F R S d N T g) :
    let A := shiftRescale q F R S N X T
    Γ ⊢[PRAAx] jetRescale q F R S N P A ≐ evalJet q F R S d N A (shiftRescale q F R S (succ d) X g) := by
  refine (shift_rescale_jet_rescale _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  ipra_rw [eq] using [subst_shiftRescale]
  exact shift_rescale_eval _ _ _ _ _ _ _ _ _ hq hF hR low

#print axioms offset_rescale_zero
#print axioms offset_rescale_add
#print axioms offset_rescale_sum
#print axioms offset_rescale_act
#print axioms shift_rescale_eval
#print axioms shift_rescale_jet_rescale
#print axioms shift_rescale_equation

end LeanProofs.IPRA.Algebra.FiniteSeries
