import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitWordList
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws

/-! # Score bounded words by the heights of units in one class -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalColumnHeight (subst_height height_congr)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n H v w i : PTm 1}
variable {R : PTm 1 → PTm 1 → Prop} {T : PTm 3}

/-- Score a matching unit by its height. A nonmatching row stands for the input itself. -/
def classScore (p : OrderProgram) (T : PTm 3) (v H : PTm 1) : PTm 2 :=
  let z : PTm 2 := var 1
  let w := inst2 (unitWords p H) (var 0) z
  let u := inst1 v z
  let d := inst1 p.d z
  sel (eqb (inst3 T w u z) zero) (height w d) (height u d)

theorem classScore_at (p : OrderProgram) (T : PTm 3) (v H i : PTm 1) :
    read (classScore p T v H) i =
      let w := read (unitWords p H) i
      sel (eqb (inst3 T w v (var 0)) zero) (height w p.d) (height v p.d) := by
  change Syn.subst ![i,var 0] (classScore p T v H) = _
  simp only [classScore,LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable.read,sel,
    PTm.subst_add,PTm.subst_mul,PTm.subst_monus,InductTactics.subst_one,subst_eqb,subst_inst3,subst_inst2,subst_height,subst_inst1,Syn.subst_var,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem UnitCongruence.score_unit (h : UnitCongruence M x p R)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (test : UnitComparison M x p R T)
    (a : UnitColumn M x p v) (H i : PTm 1) :
    ∃ w, UnitColumn M x p w ∧ R w v ∧ (read (classScore p T v H) i ≐ height w p.d) ∈
      theory M x := by
  rw [classScore_at]
  have b := word_unit ord H i
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil
      (eq_or_ne (inst3 T (read (unitWords p H) i) v (var 0)) zero)) with yes | no
  · exact ⟨_,b,(test b a).mp yes,ipra_fact [yes] => sel_one (eqb_of_eq yes)⟩
  · exact ⟨_,a,h.refl a,ipra_fact [no] => sel_zero (eqb_of_ne no)⟩

theorem UnitCongruence.score_word (h : UnitCongruence M x p R)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (test : UnitComparison M x p R T)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w) (r : R w v)
    (hw : le (height w p.d) H ∈ theory M x) :
    ∃ i, lt i (RationalColumnSearch.count p.d H) ∈ theory M x ∧
      (read (classScore p T v H) i ≐ height w p.d) ∈ theory M x := by
  obtain ⟨i,hi,e⟩ := b.word ord hw
  have z := word_unit ord H i
  have ok := (test z a).mpr (h.trans z b a (h.congr z b e) r)
  refine ⟨i,hi,?_⟩
  rw [classScore_at]
  unfold Matches at ok
  ipra_derive [ok,iz := z.integral,iw := b.integral,e]
  exact (sel_one (eqb_of_eq ok)).eqTrans (height_congr iz iw e)

#print axioms classScore_at
#print axioms UnitCongruence.score_unit
#print axioms UnitCongruence.score_word

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
