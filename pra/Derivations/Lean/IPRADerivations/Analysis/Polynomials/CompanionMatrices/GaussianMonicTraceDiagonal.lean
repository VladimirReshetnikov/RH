import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicCompanionAction
import IPRADerivations.Core.BinderTactics

/-! # Consecutive diagonal entries for multiplication by XG

At stage j the leading coefficient contributes a multiple of the
monic relation. Moving to stage j+1 also shifts the previous diagonal
entry into position j, with a zero in position zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero qmul subst_qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianPolynomialMonicCompanion (rowShape values monicValues subst_values subst_monicValues)
open GaussianPolynomialMultiplicationMatrix (stage slot slot_range slot_complement subst_stage subst_slot)
open GaussianMonicCompanionAction (column column_lookup multiplication_stage_succ scalar_dot)
open RationalArithmetic (select select_zero select_one subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def head (F G m a c x j : PTm n) :=
  entry (values (stage F G m a c j) m x) zero

def diag (F G m a c x j : PTm n) :=
  entry (values (stage F G m a c (succ j)) m x) (slot m j)

def factor (F m x j : PTm n) := entry (monicValues F m x) (succ (slot m j))

def prev (F G m a c x j : PTm n) :=
  select (Signum.sg j) qzero (entry (values (stage F G m a c j) m x) (slot m (pred j)))

ipra_subst head [subst_entry,subst_values,subst_stage]
ipra_subst diag [subst_entry,subst_values,subst_stage,subst_slot]
ipra_subst factor [subst_entry,subst_monicValues,subst_slot]
ipra_subst prev [subst_select,Signum.sg,subst_qzero,subst_entry,subst_values,subst_stage,subst_slot]

theorem prev_zero (F G m a c x : PTm n) :
    Γ ⊢[PRAAx] prev F G m a c x zero ≐ qzero :=
  select_zero _ _ _ Signum.sg_zero

theorem prev_succ (F G m a c x i : PTm n) :
    Γ ⊢[PRAAx] prev F G m a c x (succ i) ≐ diag F G m a c x i :=
  (select_one _ _ _ (Signum.sg_succ i)).eqTrans
    (entry_congr (.eqRefl _) (congrMonus (.eqRefl _) (congrSucc (pred_succ i))))

private theorem shift (R m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] GaussianMonicCompanionAction.next (column R m) m (slot m j) zero ≐
      select (Signum.sg j) qzero (entry R (slot m (pred j))) := by
  refine (GaussianRationalMonicReconstruction.select_congr
    (Common.congrSg (slot_complement m j hj)) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  refine .orE (zero_or_succ j) ?_ ?_
  · ipra_branch h
    have z := (Common.congrSg h).eqTrans Signum.sg_zero
    exact (select_zero _ _ _ z).eqTrans (select_zero _ _ _ z).eqSymm
  · ipra_branch h with [hj]
    have u := Common.sg_of_one_le (Common.one_le_of_pos h)
    have e := (Common.monus_succ_of_lt hj).eqSymm.eqTrans (congrMonus (.eqRefl m) h)
    have r := lt_congr e.eqSymm (.eqRefl m)
      (slot_range m (pred j) (le_congr h (.eqRefl m) (le_of_lt hj)))
    exact (select_one _ _ _ u).eqTrans ((column_lookup R m _ r).eqTrans
      ((entry_congr (.eqRefl R) e).eqTrans (select_one _ _ _ u).eqSymm))

theorem diag_step (F G m a c x j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] diag F G m a c x j ≐
      qsub (prev F G m a c x j) (qmul (head F G m a c x j) (factor F m x j)) :=
  let r := slot_range m j hj
  (multiplication_stage_succ F G m a c j x _ hm hF hG r).eqTrans
    ((scalar_dot _ _ _ _ _ hm r).eqTrans
      (qsub_congr (shift _ m j hj) (qmul_congr (column_lookup _ m zero hm) (.eqRefl _))))

#print axioms prev_zero
#print axioms prev_succ
#print axioms diag_step

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
