import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Logical connectives at a point of an arithmetic model

Rewrite before destructuring a conjunction or applying an implication.
For example, after `rw [mem_imp_iff] at h`, the type of `h hp` is a
membership statement, so `ipra_derive` can read its formula directly.
These equivalences hold at every point, without a generation hypothesis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {φ ψ : Fm PTm 1}

theorem mem_and_iff :
    (φ ⋏ ψ) ∈ theory M x ↔ φ ∈ theory M x ∧ ψ ∈ theory M x := Iff.rfl

theorem mem_or_iff :
    (φ ⋎ ψ) ∈ theory M x ↔ φ ∈ theory M x ∨ ψ ∈ theory M x := Iff.rfl

theorem mem_imp_iff :
    (φ ⟶ ψ) ∈ theory M x ↔ (φ ∈ theory M x → ψ ∈ theory M x) := Iff.rfl

theorem mem_neg_iff : neg φ ∈ theory M x ↔ φ ∉ theory M x := Iff.rfl

theorem mem_iff_iff : Fm.iff φ ψ ∈ theory M x ↔ (φ ∈ theory M x ↔ ψ ∈ theory M x) := by
  rw [Fm.iff, mem_and_iff, mem_imp_iff, mem_imp_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- Term form of `ipra_derive` for conclusions inferred from a proof.
For example, `have pair := ipra_fact [h, k := rows i hi] => Prf.andI h k`.
Evaluate all membership proofs before rebinding any premise names. -/
syntax "ipra_fact " "[" ipraCarry,+ "]" " => " term : term

open Lean in
macro_rules
  | `(ipra_fact [$cs,*] => $proof) => do
    let mut names : Array Ident := #[]
    let mut args : Array Term := #[]
    let mut seen : NameSet := {}
    for c in cs.getElems do
      let (id, arg) ← match c with
        | `(ipraCarry| $id:ident) => pure (id, ← `($id:ident))
        | `(ipraCarry| $id:ident := $arg:term) => pure (id, arg)
        | _ => Macro.throwUnsupported
      if seen.contains id.getId then
        Macro.throwErrorAt id s!"ipra_fact: duplicate premise name `{id.getId}`"
      seen := seen.insert id.getId
      names := names.push id
      args := args.push arg
    let mut body := proof
    for id in names, i in [:names.size] do
      let idx := Syntax.mkNumLit (toString i)
      body ← `(let $id:ident := MaximalContexts.item ctx $idx:num; $body)
    `(let ctx := ipra_uses [$args,*]; of_derivation ctx $body)

example (h : (φ ⋏ ψ) ∈ theory M x) : (φ ⋏ ψ ⋏ φ) ∈ theory M x := by
  have pair := ipra_fact [h, a := (mem_and_iff.mp h).1] => Prf.andI a (Prf.andI h.andE₂ a)
  exact pair

#print axioms mem_and_iff
#print axioms mem_or_iff
#print axioms mem_imp_iff
#print axioms mem_neg_iff
#print axioms mem_iff_iff

end LeanProofs.IPRA.Foundations.GeneratedModels
