import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainLabel
import IPRADerivations.Core.SumReflect

/-! Every supported coefficient of the actual filling polynomial has
the same charge. Its value is a sum over the original columns and
their rows, without dependence on a coefficient or a permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts traceHeightSum traceLabelWeightSum
  weighted_degree_of_supported_filling trace_label_weight_sum_congr)
open TerminalFillingSupportTrace (coefficientSupported subst_coefficientSupported trace_word_retained)
open SourceCoefficientReductionPivotDigits (trace_labels_bound_of_columns)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def uniformColumns (C F d : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  uniformRows (Syn.shift C) (fstT (entry (Syn.shift F) (var 0))) (sndT (entry (Syn.shift F) (var 0))))
ipra_subst uniformColumns [Syn.subst_shift,Syn.shift_subst]

theorem column_rows (C F d i : PTm n) (h : Γ ⊢[PRAAx] uniformColumns C F d)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] uniformRows C (fstT (entry F i)) (sndT (entry F i)) := by
  ipra_elim h at i with [hi] using [uniformColumns,subst_uniformRows,subst_fstT,subst_sndT,subst_entry]

def columnBody : PTm 2 :=
  let col := entry (sndT (var 1)) (var 0)
  rowSum (fstT (var 1)) (fstT col) (sndT col)

def fillingCharge (C F d : PTm n) := ap2 (sumF columnBody) d (pairT C F)
ipra_subst fillingCharge

theorem column_at (C F i : PTm n) :
    Γ ⊢[PRAAx] inst2 columnBody i (pairT C F) ≐
      rowSum C (fstT (entry F i)) (sndT (entry F i)) := by
  simp only [columnBody,inst2,subst_rowSum,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair C F,snd_pair C F] using [subst_rowSum,subst_fstT,subst_sndT,subst_entry]

theorem reverse_column (C F d k : PTm n) :
    Γ ⊢[PRAAx] inst2 (rflBody columnBody) k (pairT d (pairT C F)) ≐
      rowSum C (fstT (entry F (monus d (succ k)))) (sndT (entry F (monus d (succ k)))) := by
  rw [inst2_rflBody]
  exact (congrInst2 columnBody (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans
    (column_at _ _ _)

theorem trace_charge (C F d b j : PTm n)
    (support : Γ ⊢[PRAAx] coefficientSupported F b d j)
    (uniform : Γ ⊢[PRAAx] uniformColumns C F d) :
    Γ ⊢[PRAAx] traceLabelWeightSum labelWeight F b d j C d ≐ fillingCharge C F d := by
  refine Prf.eqTrans ?_ (sum_reflect columnBody d (pairT C F)).eqSymm
  refine trace_label_weight_sum_congr _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [support,uniform] using [subst_pairT,subst_coefficientSupported,subst_uniformColumns]
  have h := column_rows _ _ _ _ uniform (Common.monus_succ_lt _ _ hi)
  exact (retained_charge _ _ _ _ h (trace_word_retained _ _ _ _ _ support hi)).eqTrans
    (reverse_column _ _ _ _).eqSymm

theorem supported_charge (C F d j N T : PTm n)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) d j)
    (uniform : Γ ⊢[PRAAx] uniformColumns C F d)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T) :
    Γ ⊢[PRAAx] charge C (degreeCounts (succ T) j N) N ≐ fillingCharge C F d :=
  (charge_weights _ _ _).eqTrans
    ((weighted_degree_of_supported_filling _ _ _ _ _ _ _ support
      (trace_labels_bound_of_columns _ _ _ _ _ labels) radix).eqTrans
        (trace_charge _ _ _ _ _ support uniform))

#print axioms column_rows
#print axioms column_at
#print axioms reverse_column
#print axioms trace_charge
#print axioms supported_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
