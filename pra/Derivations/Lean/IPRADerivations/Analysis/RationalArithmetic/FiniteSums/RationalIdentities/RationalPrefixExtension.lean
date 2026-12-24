import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalCommonDenominator
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalZeroPadding
import IPRADerivations.Foundations.GeneratedModels.PrefixSelection

/-! # Extending a rational prefix by zero

The selector copies every code before the cutoff, so extending the
summation range preserves the exact output code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_imp_iff)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSumZero (zeroTail drop_tail)
open WeightedSelection (selected chooseFactor choose_yes choose_no)

private def fixAt (y : PTm 1) (f : PTm 2) : PTm 2 := inst2 f (var 0) (inst1 y (var 1))

def extendByZero (m y : PTm 1) (f : PTm 2) : PTm 2 :=
  chooseFactor m zero (fixAt y f) scalarZero

variable {M : PRAModel} {x : M.V} {m N i : PTm 1}

theorem extend_early (f : PTm 2) (y : PTm 1) (hi : lt i m ∈ theory M x) :
    (inst2 (extendByZero m y f) i (var 0) ≐ inst2 f i y) ∈ theory M x := by
  have read : inst2 (fixAt y f) i (var 0) = inst2 f i y := by
    rw [inst2]
    simp only [fixAt,subst_inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
  rw [← read]
  refine choose_yes (W := zero) (g := scalarZero) hi ?_
  simp only [selected,inst2,PTm.subst_zero]
  ipra_derive []
  exact .eqRefl _

theorem extend_late (f : PTm 2) (y : PTm 1) (hi : le m i ∈ theory M x) :
    (inst2 (extendByZero m y f) i (var 0) ≐ scalarZero) ∈ theory M x := by
  have miss : lt i m ∉ theory M x := by
    intro early
    exact (show Fm.bot ∈ theory M x from ipra_fact [hi,early] => le_lt_absurd _ hi early)
  simpa only [extendByZero,inst2,subst_scalarZero] using
    (choose_no (M := M) (x := x) (N := m) (i := i) (W := zero) (f := fixAt y f) (g := scalarZero)
      (fun h => miss h.1))

theorem extend_sum (f : PTm 2) (y : PTm 1) (cut : le m N ∈ theory M x) :
    (sum (extendByZero m y f) N (var 0) ≐ sum f m y) ∈ theory M x := by
  have tail : zeroTail (extendByZero m y f) m N (var 0) ∈ theory M x := by
    rw [zeroTail,bounded_iff M x]
    case q => exact ⟨trivial,trivial⟩
    simp only [Fm.subst_imp,Fm.subst_eq,subst_le,subst_inst2,subst_scalarZero,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,mem_imp_iff]
    exact fun _ _ late => extend_late f y late
  have front : (sum (extendByZero m y f) m (var 0) ≐ sum f m y) ∈ theory M x :=
    sum_eq_on (fun _ hi => extend_early f y hi)
  ipra_derive [cut,tail,front]
  exact (drop_tail _ _ _ _ cut tail).eqTrans front

#print axioms extend_early
#print axioms extend_late
#print axioms extend_sum

end LeanProofs.IPRA.Analysis.RationalFiniteSum
