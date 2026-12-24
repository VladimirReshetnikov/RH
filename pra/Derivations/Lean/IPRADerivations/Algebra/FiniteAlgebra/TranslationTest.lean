import IPRADerivations.Algebra.FiniteAlgebra.TranslationTable
import IPRADerivations.Foundations.GeneratedModels.FirstCoverEnumeration
import IPRADerivations.Foundations.GeneratedModels.FirstPreimage

/-! # Testing kernel membership and a bounded translate -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels

def translate (p : TranslationTable) (G : PTm 2) : PTm 3 :=
  inst3 p.op (var 0) (inst2 G (var 1) (var 2)) (var 2)

theorem translate_at (p : TranslationTable) (G : PTm 2) (a r : PTm 1) :
    inst3 (p.translate G) a r (var 0) = p.mul a (read G r) := by
  change Syn.subst ![a,r,var 0] (p.translate G) = _
  simp only [translate,mul,read,subst_inst3,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

def cosetTest (p : TranslationTable) (F G : PTm 2) (B : PTm 1) : PTm 3 :=
  monus one (eqb (inst2 F (var 0) (var 2)) (inst1 p.e (var 2))) +
  monus (succ (FirstPreimage.inverse (p.translate G) B)) (inst1 B (var 2))

private theorem cosetTest_at (p : TranslationTable) (F G : PTm 2) (B a b : PTm 1) :
    inst3 (p.cosetTest F G B) a b (var 0) =
      monus one (eqb (read F a) p.e) +
      monus (succ (inst3 (FirstPreimage.inverse (p.translate G) B) a b (var 0))) B := by
  simp only [inst3,cosetTest,read,PTm.subst_add,PTm.subst_monus,PTm.subst_succ,
    one,PTm.subst_zero,subst_eqb,subst_inst2,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem matches_iff {M : PRAModel} {x : M.V} (p : TranslationTable) (F G : PTm 2) (B a b : PTm 1) :
    FirstCover.Matches M x (p.cosetTest F G B) (var 0) a b ↔
      (read F a ≐ p.e) ∈ theory M x ∧
      ∃ r, lt r B ∈ theory M x ∧ (p.mul a (read G r) ≐ b) ∈ theory M x := by
  have pre := FirstPreimage.inverse_lt_iff (M := M) (x := x) (p.translate G) B a b
  simp only [translate_at] at pre
  rw [FirstCover.Matches,cosetTest_at,← pre]
  constructor
  · intro h
    exact ⟨ipra_fact [h] => Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left h),
      ipra_fact [h] => Common.add_eq_zero_right h⟩
  · rintro ⟨eq,hit⟩
    ipra_derive [eq,hit]
    exact (congrAdd (Common.eqb_compl_zero_of_eq eq) hit).eqTrans (add_zero zero)

#print axioms translate_at
#print axioms matches_iff

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
