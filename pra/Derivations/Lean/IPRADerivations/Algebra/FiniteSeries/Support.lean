import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Support of a Cauchy product below a finite cutoff -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The permitted indices are the zeros of a primitive recursive test.
The code x holds the parameters of the test. -/
def jetSupport (f : PTm 2) (x q F N A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 f (var 0) (Syn.shift x) ≐ zero) ⟶
    entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst jetSupport [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_entry,subst_coeffZero]

/-- Closure is needed only on the diagonal being read. -/
def supportDiagonal (f : PTm 2) (x m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ zero ⟶
    inst2 f (monus (Syn.shift m) (var 0)) (Syn.shift x) ≐ zero ⟶
    inst2 f (Syn.shift m) (Syn.shift x) ≐ zero)
omit [Coefficients] in
ipra_subst supportDiagonal [Syn.subst_shift,Syn.shift_subst,subst_inst2]

def supportClosed (f : PTm 2) (x N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ supportDiagonal f (Syn.shift x) (var 0))
omit [Coefficients] in
ipra_subst supportClosed [Syn.subst_shift,Syn.shift_subst,subst_supportDiagonal]

theorem jet_support_at (f : PTm 2) (x q F N A i : PTm n) (hA : Γ ⊢[PRAAx] jetSupport f x q F N A)
    (hi : Γ ⊢[PRAAx] lt i N) (out : Γ ⊢[PRAAx] neg (inst2 f i x ≐ zero)) :
    Γ ⊢[PRAAx] entry A i ≐ coeffZero q F := by
  ipra_elim hA at i with [hi,out] using [jetSupport,subst_inst2,subst_entry,subst_coeffZero]

private theorem excluded_pair (f : PTm 2) (x q F R S N A B m i : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport f x q F N A) (hB : Γ ⊢[PRAAx] jetSupport f x q F N B)
    (hm : Γ ⊢[PRAAx] lt m N) (out : Γ ⊢[PRAAx] neg (inst2 f m x ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (succ m))
    (rule : Γ ⊢[PRAAx] inst2 f i x ≐ zero ⟶ inst2 f (monus m i) x ≐ zero ⟶ inst2 f m x ≐ zero) :
    Γ ⊢[PRAAx] coeffMul q F R S (entry A i) (entry B (monus m i)) ≐ coeffZero q F := by
  ipra_cases (eq_or_ne (inst2 f i x) zero) as [inside,away] with [hA,hB,hm,out,hi,rule]
  · have miss : _ ⊢[PRAAx] neg (inst2 f (monus m i) x ≐ zero) :=
      .impI (out.wk.impE ((rule.impE inside).wk.impE .hyp0))
    have right := jet_support_at _ _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self m i) hm) miss
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) right).eqTrans (empty_product _ _ _ _ _)
  · have left := jet_support_at _ _ _ _ _ _ _ hA (lt_of_le_of_lt (Common.le_of_lt_succ hi) hm) away
    exact (mul_pair_congr _ _ _ _ left (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem jet_support_mul (f : PTm 2) (x q F R S N A B : PTm n)
    (closed : Γ ⊢[PRAAx] supportClosed f x N)
    (hA : Γ ⊢[PRAAx] jetSupport f x q F N A) (hB : Γ ⊢[PRAAx] jetSupport f x q F N B) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetMul q F R S N A B) := by
  unfold supportClosed at closed
  unfold jetSupport
  ipra_enter [hm,out] with [hA,hB] using [subst_jetSupport,subst_jetMul,subst_inst2]
  have row := closed.allOpen.wk2.impE hm
  refine (jet_mul_at _ _ _ _ _ _ _ _ hm).eqTrans (fold_zero _ _ _ _ _ ?_)
  ipra_enter [hi] with [hA,hB,hm,out,row] using [subst_jetSupport,subst_inst2,subst_crossData,subst_supportDiagonal]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
  refine excluded_pair _ _ _ _ _ _ _ _ _ _ _ hA hB hm out hi ?_
  ipra_elim row at (var 0) with [hi] using [supportDiagonal,subst_inst2]

#print axioms jet_support_at
#print axioms jet_support_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
