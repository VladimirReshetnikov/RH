import IPRADerivations.Algebra.FiniteSeries.CongruenceSupport
import IPRADerivations.Algebra.FiniteSeries.CutBelow
import IPRADerivations.Algebra.FiniteSeries.EntrySum
import IPRADerivations.Algebra.FiniteSeries.EvaluationLeading
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! # The first positive degree of a substituted series in a residue class

If B has degrees divisible by I and H has zero constant coefficient,
then B(H) has no positive terms before degree I. Only the degree-I
term of B contributes there, even if the constant term of B is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every positive row of an evaluation ignores the outer constant. -/
theorem eval_jet_positive_cut (q F R S d N H B i : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) (hn : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N H B) i ≐
      entry (evalJet q F R S d N H (cutBelow q F (succ d) B one)) i := by
  refine entry_sum_congr _ _ _ _ _ _ _ _ _ hn ?_
  ipra_enter [hj] with [hi,hn] using [subst_taylorData,subst_cutBelow]
  ipra_scope j sh Δ shifting [q,F,R,S,N,H,i]
  refine (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (entry_congr (taylor_body_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm
  ipra_cases (zero_or_succ j) as [z,s] with [hi,hn,hj]
  · have vanish : (j ≐ zero) :: Δ ⊢[PRAAx] entry (jetPower q' F' R' S' N' H' j) i' ≐ coeffZero q' F' := by
      have atZero := (jet_power_congr q' F' R' S' N' (.eqRefl H') z).eqTrans (jet_power_zero _ _ _ _ _ _)
      refine (entry_congr atZero (.eqRefl _)).eqTrans ((sequence_decode constantBody hn).eqTrans ?_)
      ipra_rw [Common.pos_of_one_le hi,constant_succ] using [subst_inst2]
    refine (jet_act_at _ _ _ _ _ _ _ _ hn).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hn).eqSymm)
    refine ((mul_pair_congr _ _ _ _ (.eqRefl _) vanish).eqTrans (empty_product _ _ _ _ _)).eqTrans ?_
    exact ((mul_pair_congr _ _ _ _ (.eqRefl _) vanish).eqTrans (empty_product _ _ _ _ _)).eqSymm
  · refine entry_congr (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)) (.eqRefl _)
    exact (jet_entry _ _).eqTrans ((jet_entry _ _).eqTrans
      (cut_below_keep _ _ _ _ _ _ hj (Common.one_le_of_pos s))).eqSymm

theorem congruence_support_zero_gap (q F N I B i : PTm n)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I zero B)
    (hi : Γ ⊢[PRAAx] le one i) (gap : Γ ⊢[PRAAx] lt i I) (hn : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry B i ≐ coeffZero q F := by
  have small := (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans hi (le_of_lt gap))) gap).andE₂
  refine congruence_support_at _ _ _ _ _ _ _ supp hn (.impI ?_)
  exact lt_irrefl zero _ (lt_congr (.eqRefl zero)
    (small.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans (rem_zero _))) hi.wk)

private theorem class_zero_row (q F R S d N H B I i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (low : Γ ⊢[PRAAx] jetVanish q F N H one)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F (succ d) I zero B)
    (hi : Γ ⊢[PRAAx] le one i) (gap : Γ ⊢[PRAAx] le i I)
    (hd : Γ ⊢[PRAAx] le i d) (hn : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N H B) i ≐
      coeffMul q F R S (entry B i) (coeffPower q F R S (entry H one) i) := by
  have start : Γ ⊢[PRAAx] jetVanish q F (succ d) (cutBelow q F (succ d) B one) i := by
    unfold jetVanish
    ipra_enter [hj,before] with [supp,gap] using [subst_cutBelow,subst_congruenceSupport]
    ipra_cases (lt_or_le (var 0) one) as [z,s] with [hj,before,supp,gap]
    · exact jet_vanish_at _ _ _ _ _ _ (cut_below_vanish _ _ _ _ _) hj z
    · exact (cut_below_keep _ _ _ _ _ _ hj s).eqTrans
        (congruence_support_zero_gap _ _ _ _ _ _ supp s (lt_of_lt_of_le before gap) hj)
  refine (eval_jet_positive_cut _ _ _ _ _ _ _ _ _ hi hn).eqTrans ?_
  exact (eval_jet_leading_power _ _ _ _ _ _ _ _ _ hq low start hd hn).eqTrans
    (mul_pair_congr _ _ _ _ (cut_below_keep _ _ _ _ _ _ (Common.lt_succ_of_le hd) hi) (.eqRefl _))

theorem eval_jet_class_zero_leading (q F R S d N H B I : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (low : Γ ⊢[PRAAx] jetVanish q F N H one)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F (succ d) I zero B)
    (hI : Γ ⊢[PRAAx] le one I) (hd : Γ ⊢[PRAAx] le I d) (hn : Γ ⊢[PRAAx] lt I N) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N H B) I ≐
      coeffMul q F R S (entry B I) (coeffPower q F R S (entry H one) I) :=
  class_zero_row _ _ _ _ _ _ _ _ _ _ hq low supp hI (le_refl _) hd hn

theorem eval_jet_class_zero_gap (q F R S d N H B I i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (low : Γ ⊢[PRAAx] jetVanish q F N H one)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F (succ d) I zero B)
    (hi : Γ ⊢[PRAAx] le one i) (gap : Γ ⊢[PRAAx] lt i I)
    (hd : Γ ⊢[PRAAx] le i d) (hn : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d N H B) i ≐ coeffZero q F := by
  refine (class_zero_row _ _ _ _ _ _ _ _ _ _ hq low supp hi (le_of_lt gap) hd hn).eqTrans ?_
  have vanish := congruence_support_zero_gap _ _ _ _ _ _ supp hi gap (Common.lt_succ_of_le hd)
  exact (mul_pair_congr _ _ _ _ vanish (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

#print axioms eval_jet_positive_cut
#print axioms congruence_support_zero_gap
#print axioms eval_jet_class_zero_leading
#print axioms eval_jet_class_zero_gap

end LeanProofs.IPRA.Algebra.FiniteSeries
