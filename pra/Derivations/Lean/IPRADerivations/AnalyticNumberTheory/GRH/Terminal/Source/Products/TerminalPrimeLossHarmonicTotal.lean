import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossSlots
import IPRADerivations.Probability.Independence
import IPRADerivations.Core.SumTactics
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.Harmonic

/-! The four slots have the exact total of four times the one-column
harmonic charge. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossHarmonicTotal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h)
open LeanProofs.IPRA.Foundations.SumFlatten (flatten)
open LeanProofs.IPRA.Probability.Independence (cm_pt)
open LeanProofs.IPRA.Probability.Lotus (cmB sum_const_mul)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open TerminalPrimeLossSlots (data weight)
open private weightBody from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossSlots

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem row (m P T F i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB weightBody) i (data m P T F) ≐ (num 4*T)*quo F (succ i) := by
  let y := pairT (pairT m P) (pairT T F)
  let credit := T*quo F (succ i)
  refine (oB_at weightBody i (num 4) y).eqTrans ?_
  refine (sum_const_of (rowB weightBody) (num 4) credit (pairT i y) (.allI (.impI ?_))).eqTrans (by unfold credit; ipra_ring)
  rw [shift_pairT,inst2_rowB]
  let i' := Syn.shift i
  let m' := Syn.shift m
  let P' := Syn.shift P
  let T' := Syn.shift T
  let F' := Syn.shift F
  let y' := pairT (pairT m' P') (pairT T' F')
  have yShift : Syn.shift y = y' := by simp only [y,y',m',P',T',F',shift_pairT]
  have creditShift : Syn.shift credit = T'*quo F' (succ i') := by
    simp only [credit,T',F',i',Syn.shift,PTm.subst_mul,quo,subst_ap2,PTm.subst_succ]
  rw [yShift,creditShift]
  simp only [weightBody,inst3,quo,subst_ap2,subst_fstT,subst_sndT,PTm.subst_mul,Syn.subst_var,PTm.subst_succ,
    Matrix.cons_val_zero,Matrix.cons_val_two]
  let Δ := lt (var 0) (Syn.shift (num 4 : PTm n)) :: Γ.map Fm.shift
  have state := (congrSnd (snd_pair (Γ := Δ) i' y')).eqTrans (snd_pair (pairT m' P') (pairT T' F'))
  exact congrMul ((congrFst state).eqTrans (fst_pair T' F'))
    (congrAp2 quoF ((congrSnd state).eqTrans (snd_pair T' F')) (congrSucc (fst_pair i' y')))

theorem total (m P T F N : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF weight) (N*num 4) (data m P T F) ≐ (num 4*T)*S N F := by
  have flat := flatten weightBody (x := pairT (pairT m P) (pairT T F))
    (LeanProofs.IPRA.Common.succ_pos (Γ := Γ) (num 3)) N
  refine flat.eqTrans ?_
  refine (sum_congr_bounded (oB weightBody) (cmB hB) (data m P T F) (pairT (num 4*T) F) N
    (.allI (.impI ?_))).eqTrans (sum_const_mul hB N (num 4*T) F)
  rw [shift_pairT]
  have u : Syn.shift (num 4*T) = num 4*Syn.shift T := by
    simp only [Syn.shift,PTm.subst_mul,PTm.subst_num]
  rw [u]
  have left : Syn.shift (data m P T F) = data (Syn.shift m) (Syn.shift P) (Syn.shift T) (Syn.shift F) := by
    simp only [Syn.shift,data,subst_pairT,PTm.subst_num]
  rw [left]
  exact (row (Syn.shift m) (Syn.shift P) (Syn.shift T) (Syn.shift F) (var 0)).eqTrans
    (by simpa only [inst2_h] using (cm_pt hB (var 0) (num 4*Syn.shift T) (Syn.shift F)).eqSymm)

#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossHarmonicTotal
