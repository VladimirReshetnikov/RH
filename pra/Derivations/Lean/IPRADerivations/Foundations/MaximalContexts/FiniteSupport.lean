import IPRADerivations.Foundations.MaximalContexts.Consistent

/-! # A common finite context for several derivations

Each property holds in every context containing its finite list of
assumptions. Concatenating the lists gives one context for both properties. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.MaximalContexts

open_ipra

variable {n : ℕ} {S : Set (Fm PTm n)} {φ : Fm PTm n} {P Q : List (Fm PTm n) → Prop}

def Supported (S : Set (Fm PTm n)) (P : List (Fm PTm n) → Prop) : Prop :=
  ∃ Δ, Uses S Δ ∧ ∀ {Γ}, Δ ⊆ Γ → P Γ

theorem Supported.fact (h : φ ∈ S) : Supported S (fun Γ => Γ ⊢[PRAAx] φ) :=
  ⟨[φ], prepend h Uses.nil, fun {_} sub => .hyp (sub List.mem_cons_self)⟩

theorem Supported.pure (h : ∀ Γ, P Γ) : Supported S P :=
  ⟨[], Uses.nil, fun {Γ} _ => h Γ⟩

theorem Supported.and (p : Supported S P) (q : Supported S Q) :
    Supported S (fun Γ => P Γ ∧ Q Γ) := by
  obtain ⟨Δ, use, left⟩ := p
  obtain ⟨Ω, other, right⟩ := q
  refine ⟨Δ ++ Ω, ?_, ?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (use a) (other a)
  · intro Γ sub
    exact ⟨left (fun {_} h => sub (List.mem_append_left _ h)),
      right (fun {_} h => sub (List.mem_append_right _ h))⟩

theorem Supported.map (p : Supported S P) (f : ∀ {Γ}, P Γ → Q Γ) : Supported S Q := by
  obtain ⟨Δ, use, prove⟩ := p
  exact ⟨Δ, use, fun {_} sub => f (prove sub)⟩

theorem Supported.obtain_context (p : Supported S P) : ∃ Γ, Uses S Γ ∧ P Γ := by
  obtain ⟨Δ, use, prove⟩ := p
  exact ⟨Δ, use, prove (fun {_} h => h)⟩

#print axioms Supported.fact
#print axioms Supported.pure
#print axioms Supported.and
#print axioms Supported.map
#print axioms Supported.obtain_context

end LeanProofs.IPRA.Foundations.MaximalContexts
