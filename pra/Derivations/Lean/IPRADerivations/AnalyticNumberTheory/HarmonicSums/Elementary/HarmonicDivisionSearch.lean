import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.Foundations.GeneratedModels.FirstZeroTest
import IPRADerivations.Core.Descent

/-! # Finding the first divisor of a row in a padded table

The first K positions are occupied. A quotient index below the table
length E indicates divisibility. Search the first J divisors. The
stopping stage is one past the first hit, J + 1 if none and zero
on padding. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstZeroTest (first subst_first first_iff)
open Totatives (sg_lt sg_le)

def test (B : PTm 3) (E : PTm 1) : PTm 3 := monus (succ B) (inst1 E (var 2))

def stop (B : PTm 3) (E K J : PTm 1) : PTm 2 :=
  sg (monus (inst1 K (var 1)) (var 0)) *
    succ (first (test B E) (inst1 J (var 1)) (var 0) (var 1))

theorem test_at (B : PTm 3) (E i l : PTm 1) :
    inst3 (test B E) i l (var 0) = monus (succ (inst3 B i l (var 0))) E := by
  simp only [test,inst3,PTm.subst_monus,PTm.subst_succ,subst_inst1,Syn.subst_var,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem stop_at (B : PTm 3) (E K J l : PTm 1) :
    inst2 (stop B E K J) l (var 0) =
      sg (monus K l) * succ (first (test B E) J l (var 0)) := by
  simp only [stop,inst2,sg,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,
    subst_first,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

variable {M : PRAModel} {x : M.V} {E K J l t : PTm 1}

def avoids (M : PRAModel) (x : M.V) (B : PTm 3) (E l t : PTm 1) : Prop :=
  ∀ i, lt i t ∈ theory M x → lt (inst3 B i l (var 0)) E ∉ theory M x

theorem search_iff (B : PTm 3) (E l : PTm 1) (ht : le t J ∈ theory M x) :
    le t (first (test B E) J l (var 0)) ∈ theory M x ↔ avoids M x B E l t := by
  rw [first_iff ht]
  simp only [avoids,test_at,lt,le]

theorem live_iff (B : PTm 3) (E K l : PTm 1) (ht : le t J ∈ theory M x) :
    lt t (inst2 (stop B E K J) l (var 0)) ∈ theory M x ↔
      lt l K ∈ theory M x ∧ avoids M x B E l t := by
  rw [stop_at,← search_iff B E l ht]
  have cases : (lt l K ⋎ le K l) ∈ theory M x := by
    ipra_derive []
    exact lt_or_le _ _
  rcases mem_or_iff.mp cases with occupied | padding
  · have read := ipra_fact [occupied] =>
      (congrMul (sg_lt occupied) (.eqRefl (succ (first (test B E) J l (var 0))))).eqTrans (one_mul _)
    constructor
    · intro live
      exact ⟨occupied,ipra_fact [live,read] => Order.le_of_lt_succ (lt_congr (.eqRefl _) read live)⟩
    · rintro ⟨_,h⟩
      exact ipra_fact [h,read] => lt_congr (.eqRefl _) read.eqSymm (Order.lt_succ_of_le h)
  · constructor
    · intro live
      have impossible : lt t zero ∈ theory M x := by
        ipra_derive [padding,live]
        exact lt_congr (.eqRefl _) ((congrMul (sg_le padding) (.eqRefl _)).eqTrans (zero_mul _)) live
      exact False.elim (show Fm.bot ∈ theory M x from
        ipra_fact [impossible] => lt_zero_absurd _ impossible)
    · rintro ⟨h,_⟩
      ipra_derive [h,padding]
      exact le_lt_absurd _ padding h

#print axioms test_at
#print axioms stop_at
#print axioms search_iff
#print axioms live_iff

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division
