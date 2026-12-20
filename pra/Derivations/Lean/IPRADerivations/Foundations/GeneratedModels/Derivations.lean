import IPRADerivations.Foundations.MaximalContexts.Model

/-! Apply an iPRA derivation to facts known at a point of an arithmetic model. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations

open_ipra
open ModelCompleteness (PRAModel)
open MaximalContexts (Uses)

namespace GeneratedModels

/-- Soundness at one point, with the context inferred from its membership proofs. -/
theorem of_derivation {M : PRAModel} {x : M.V} {Γ : List (Fm PTm 1)} {φ : Fm PTm 1}
    (use : Uses (theory M x) Γ) (p : Γ ⊢[PRAAx] φ) : φ ∈ theory M x :=
  M.sound p ![x] use

variable {M : PRAModel} {x : M.V}

/-- A property holds beyond some term value in the indicated theory. -/
def Eventually (Ω : Set (Fm PTm 1)) (p : PTm 1 → Prop) :=
  ∃ u : PTm 1, ∀ v : PTm 1, le u v ∈ Ω → p v

/-- The sum of two thresholds works for both properties. -/
theorem Eventually.and {p q : PTm 1 → Prop}
    (a : Eventually (theory M x) p) (b : Eventually (theory M x) q) :
    Eventually (theory M x) (fun v => p v ∧ q v) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨u+v,fun w h => ⟨hu w ?_,hv w ?_⟩⟩
  · exact of_derivation (ipra_uses [h]) (le_trans (le_add_right _ _) Prf.hyp0)
  · exact of_derivation (ipra_uses [h]) (le_trans (le_add_left _ _) Prf.hyp0)

/-- Raise the threshold to include a prescribed lower bound. -/
theorem Eventually.above {p : PTm 1 → Prop} (a : Eventually (theory M x) p) (u : PTm 1) :
    Eventually (theory M x) (fun v => le u v ∈ theory M x ∧ p v) :=
  Eventually.and ⟨u, fun _ h => h⟩ a

/-- Failure of an eventual property gives counterexamples beyond every term. -/
theorem not_eventually_iff {Ω : Set (Fm PTm 1)} {p : PTm 1 → Prop} :
    ¬ Eventually Ω p ↔ ∀ u, ∃ v, le u v ∈ Ω ∧ ¬ p v := by
  constructor
  · intro h u
    obtain ⟨v, miss⟩ := not_forall.mp (fun a => h ⟨u, a⟩)
    exact ⟨v, Classical.not_imp.mp miss⟩
  · rintro h ⟨u, hu⟩
    obtain ⟨v, hv, miss⟩ := h u
    exact miss (hu v hv)

theorem Eventually.realize {p : PTm 1 → Prop} (a : Eventually (theory M x) p) :
    ∃ v, p v := by
  obtain ⟨v,h⟩ := a
  exact ⟨v,h v (of_derivation .nil (le_refl v))⟩

#print axioms of_derivation
#print axioms Eventually.and
#print axioms Eventually.above
#print axioms not_eventually_iff
#print axioms Eventually.realize

end GeneratedModels
end LeanProofs.IPRA.Foundations
