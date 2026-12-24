import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Permutations from pointwise bounds and inverse equations -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)

variable {M : PRAModel} {x : M.V} {p q : PTm 2} {N z : PTm 1}

private theorem embeds_of_map (h : ∀ j, lt j N ∈ theory M x →
    lt (inst2 p j z) N ∈ theory M x ∧ (inst2 q (inst2 p j z) z ≐ j) ∈ theory M x) :
    embeds p q N N z ∈ theory M x := by
  rw [embeds,bounded_iff M x]
  case q => exact ⟨trivial,trivial⟩
  simp only [Fm.subst_and,Fm.subst_eq,subst_lt,subst_inst2,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift,mem_and_iff]
  exact h

theorem permutes_of_maps
    (f : ∀ j, lt j N ∈ theory M x →
      lt (inst2 p j z) N ∈ theory M x ∧ (inst2 q (inst2 p j z) z ≐ j) ∈ theory M x)
    (g : ∀ j, lt j N ∈ theory M x →
      lt (inst2 q j z) N ∈ theory M x ∧ (inst2 p (inst2 q j z) z ≐ j) ∈ theory M x) :
    permutes p q N z ∈ theory M x := by
  ipra_derive [fwd := embeds_of_map f, rev := embeds_of_map g]
  exact of_embeddings fwd rev

#print axioms permutes_of_maps

end LeanProofs.IPRA.Analysis.RationalPermutationSum
