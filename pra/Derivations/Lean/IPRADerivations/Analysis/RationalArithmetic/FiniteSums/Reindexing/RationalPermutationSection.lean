import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections

/-! # A bounded section determines a permutation of a finite interval

The section is injective and hence covers the interval. This also
gives the range bound for the original map. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Foundations.BoundedInverse
  (boundedRange boundedLeftInv bounded_right_of_left_inv)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory boundedInto_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)

variable {M : PRAModel} {x : M.V} {p q : PTm 2} {N z : PTm 1}

theorem permutes_of_section
    (g : ∀ j, lt j N ∈ theory M x →
      lt (inst2 q j z) N ∈ theory M x ∧ (inst2 p (inst2 q j z) z ≐ j) ∈ theory M x) :
    permutes p q N z ∈ theory M x := by
  have range : boundedRange q N z ∈ theory M x :=
    boundedInto_iff.mpr fun j hj => (g j hj).1
  have inv : boundedLeftInv q p N z z ∈ theory M x := by
    rw [boundedLeftInv,bounded_iff M x]
    case q => exact trivial
    simp only [Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    exact fun j hj => (g j hj).2
  ipra_derive [range,inv]
  have back := bounded_right_of_left_inv q p N z z range inv
  exact .andI back.andE₁ (.andI range (.andI back.andE₂ inv))

#print axioms permutes_of_section

end LeanProofs.IPRA.Analysis.RationalPermutationSum
