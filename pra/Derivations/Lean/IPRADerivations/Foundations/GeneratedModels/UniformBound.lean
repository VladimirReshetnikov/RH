import IPRADerivations.Foundations.GeneratedModels.Restriction
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # A uniform bound from generated models

For a directed family of bounds, a quantifier-free formula holds
above a single bound in iPRA exactly when it holds at every generated
point satisfying the whole family. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra


open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TermHull (hull point generated reflect truth_at_point)

theorem uniform_bound_iff {ι : Type} [Inhabited ι] (t : PTm 1) (B : ι → PTm 1)
    (join : Henkin.joins B) {P : Fm PTm 1} (q : P.QF) :
    (∃ k, [le (B k) t] ⊢[PRAAx] P) ↔
      ∀ (M : PRAModel) (x : M.V), Generated M x →
        (∀ i, le (B i) t ∈ theory M x) → P ∈ theory M x := by
  constructor
  · rintro ⟨k,h⟩ M x _ high
    exact of_derivation (ipra_uses [high k]) h
  · intro h
    obtain ⟨k,hk⟩ := Henkin.uniform (le t t) P t B join (.qf (le_QF _ _)) (.qf q)
      (fun M x _ high => reflect M x q (h (hull M x) (point M x) (generated M x)
        (fun i => (truth_at_point M x (le_QF _ _)).mpr (high i))))
    exact ⟨k,hk.impI.impE (le_refl _)⟩

#print axioms uniform_bound_iff

end LeanProofs.IPRA.Foundations.GeneratedModels
