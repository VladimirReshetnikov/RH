import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Counting by an injection checked on named terms

The bounds need not be standard. Bounded search would name a row
outside the target or two distinct rows with the same value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open BoundedInverse
open ModelCompleteness (PRAModel)
open TermHull (bounded_iff bounded_pair_iff)
open private distinctRow from IPRADerivations.Foundations.BoundedInverse

variable {D : PRAModel} {x : D.V} {M N y : PTm 1} {f : PTm 2}

theorem boundedInto_iff : boundedInto f M N y ∈ theory D x ↔
    ∀ i : PTm 1, lt i M ∈ theory D x → lt (inst2 f i y) N ∈ theory D x := by
  rw [boundedInto, bounded_iff D x]
  case q => exact trivial
  simp only [subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]

theorem boundedInjective_iff : boundedInjective f M y ∈ theory D x ↔
    ∀ i j : PTm 1, lt i M ∈ theory D x → lt j M ∈ theory D x →
      (inst2 f i y ≐ inst2 f j y) ∈ theory D x → (i ≐ j) ∈ theory D x := by
  rw [boundedInjective, distinctRow, bounded_pair_iff D x]
  case q => exact ⟨trivial, trivial⟩
  simp only [Fm.subst_imp,Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.up_zero,Syn.inst_zero,
    Syn.subst_up_shift,Syn.subst_inst_shift,mem_imp_iff]

theorem injection_le (f : PTm 2) (y : PTm 1)
    (into : ∀ i, lt i M ∈ theory D x → lt (inst2 f i y) N ∈ theory D x)
    (inj : ∀ i j, lt i M ∈ theory D x → lt j M ∈ theory D x →
      (inst2 f i y ≐ inst2 f j y) ∈ theory D x → (i ≐ j) ∈ theory D x) :
    le M N ∈ theory D x := by
  ipra_derive [range := boundedInto_iff.mpr into,oneToOne := boundedInjective_iff.mpr inj]
  exact bounded_injection_le f M N y range oneToOne

#print axioms boundedInto_iff
#print axioms boundedInjective_iff
#print axioms injection_le

end LeanProofs.IPRA.Foundations.GeneratedModels
