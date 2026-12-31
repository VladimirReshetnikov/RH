import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.MaximalContexts.Instances

/-! # Introducing a bounded variable at a generator

In a generated model every element is named by a unary term. This
allows a bounded universal statement to be checked on the named
indices with their original bound. The body may itself be quantified. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

theorem all_lt_iff {M : PRAModel} {x : M.V} (g : Generated M x) (N : PTm 1) (φ : Fm PTm 2) :
    Fm.all (lt (var 0) (Syn.shift N) ⟶ φ) ∈ theory M x ↔
      ∀ t : PTm 1, lt t N ∈ theory M x → φ.subst (Syn.inst t) ∈ theory M x := by
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,mem_imp_iff]

/-- `ipra_model_enter gen [i, hi] using [subst_row]` introduces the
named term i and its bound hi for a universal goal in the theory of
a generator. Supply substitution rules for the body after the guard. -/
syntax "ipra_model_enter " term:max " [" ident ", " ident "]"
  " using " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| ipra_model_enter $g [$t, $h] using [$ls,*]) =>
    `(tactic| (
      refine (all_lt_iff $g _ _).mpr ?_
      intro $t $h
      simp only [Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero, $ls,*]))

#print axioms all_lt_iff

end LeanProofs.IPRA.Foundations.GeneratedModels
