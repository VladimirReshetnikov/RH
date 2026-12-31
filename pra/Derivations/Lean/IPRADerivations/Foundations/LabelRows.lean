import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.Table

/-! # Reading rows through a label program

A list of labels pulls back a list of row codes. The new list can
repeat rows. Reading a cell requires only a bound on the new index,
since the row code itself is copied unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.Table

open_ipra
open MasterCertificate (entry sequence subst_sequence subst_entry sequence_decode sequence_length)
open SequenceComposition (length entry_congr sequence_congr_bounded)
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t N : PTm n}

def labelRowBody (F : PTm 2) : PTm 2 :=
  entry (sndT (var 1)) (inst2 F (var 0) (fstT (var 1)))

def labelRows (F : PTm 2) (N y A : PTm n) :=
  sequence (labelRowBody F) N (pairT y A)

ipra_subst labelRows [subst_sequence]

theorem label_rows_length (F : PTm 2) (N y A : PTm n) :
    Γ ⊢[PRAAx] length (labelRows F N y A) ≐ N := sequence_length _ _ _

theorem label_row_body (F : PTm 2) (t y A : PTm n) :
    Γ ⊢[PRAAx] inst2 (labelRowBody F) t (pairT y A) ≐ entry A (inst2 F t y) := by
  ipra_eval! [labelRowBody,subst_entry,subst_inst2]

theorem label_row_at (F : PTm 2) (y A : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] entry (labelRows F N y A) t ≐ entry A (inst2 F t y) := by
  exact (sequence_decode (labelRowBody F) (x := pairT y A) ht).eqTrans (label_row_body F t y A)

theorem label_cell_at (F : PTm 2) (y A j : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] cell (labelRows F N y A) t j ≐ cell A (inst2 F t y) j :=
  entry_congr (label_row_at F y A ht) (.eqRefl j)

theorem label_rows_eq {M : PRAModel} {z : M.V} {F G : PTm 2} {N x y : PTm 1} (A : PTm 1)
    (h : ∀ t, lt t N ∈ theory M z → (inst2 F t x ≐ inst2 G t y) ∈ theory M z) :
    (labelRows F N x A ≐ labelRows G N y A) ∈ theory M z := by
  have terms : Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 F (var 0) (Syn.shift x) ≐ inst2 G (var 0) (Syn.shift y)) ∈ theory M z := by
    refine (bounded_iff M z _ ?_ N).mpr ?_
    · exact trivial
    simpa only [Fm.subst_eq,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h
  ipra_derive [terms]
  unfold labelRows
  refine sequence_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  have v := Prf.impE terms.allOpen.wk Prf.hyp0
  simp only [Syn.shift,subst_pairT]
  exact (label_row_body F _ _ _).eqTrans
    ((entry_congr (.eqRefl _) v).eqTrans (label_row_body G _ _ _).eqSymm)

#print axioms label_rows_eq
#print axioms label_row_body
#print axioms label_rows_length
#print axioms label_row_at
#print axioms label_cell_at

end LeanProofs.IPRA.Foundations.Table
