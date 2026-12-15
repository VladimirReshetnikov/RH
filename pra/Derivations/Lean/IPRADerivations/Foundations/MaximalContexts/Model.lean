import IPRADerivations.Foundations.MaximalContexts.Closure
import IPRADerivations.Foundations.ModelCompleteness

/-! The formulas true at an element of a PRA model form a maximal consistent set. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MaximalContexts (Consistent incompatible)

def theory (M : PRAModel) (x : M.V) : Set (Fm PTm 1) := {φ | M.tm.Holds φ ![x]}

theorem maximal (M : PRAModel) (x : M.V) : Maximal Consistent (theory M x) := by
  constructor
  · intro Δ use bot
    exact M.sound bot ![x] use
  · intro T ok sub φ h
    by_contra absent
    have neg : (φ ⟶ Fm.bot) ∈ theory M x := absent
    exact incompatible ok h (sub neg)

def Generated (M : PRAModel) (x : M.V) : Prop :=
  ∀ y : M.V, ∃ t : PTm 1, M.tm.eval t ![x] = y

#print axioms maximal

end LeanProofs.IPRA.Foundations.GeneratedModels
