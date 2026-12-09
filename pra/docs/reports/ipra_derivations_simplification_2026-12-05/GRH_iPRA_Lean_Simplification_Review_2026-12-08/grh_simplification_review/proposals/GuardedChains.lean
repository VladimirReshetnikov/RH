import ConciseIPRA.Deduction

/-!
# Reusable implication-chain/context adapters

Review candidate for RH at 03f1cb4ca1db4a18a1c9b70b7d5c26127a741011.
Generalizes PrincipalSourceFloorNode.guarded and its two context adapters
from PRAAx/PTm to every object language and theory. The folded formula and
the order of the guards are unchanged. No semantic reflection is used.

Validation: compiled against the pinned repository with Lean 4.32.0.
Positive and nonempty-context tests below pass; printed declarations use
only propext and Quot.sound. This does not assert a full GRH rebuild.
-/

set_option autoImplicit false

namespace LeanProofs.ConciseIPRA.GuardedChains

open scoped Fm

variable {T : ℕ → Type} [Syn T] {Ax : Theory T} {n : ℕ}

def guarded (gs : List (Fm T n)) (φ : Fm T n) : Fm T n :=
  gs.foldr Fm.imp φ

omit [Syn T] in
private theorem move_guard (g : Fm T n) (gs Δ : List (Fm T n)) :
    (g :: gs) ++ Δ ⊆ gs ++ (g :: Δ) := by
  intro ψ h
  simp only [List.mem_append, List.mem_cons, or_assoc, or_left_comm] at h ⊢
  exact h

omit [Syn T] in
private theorem restore_guard (g : Fm T n) (gs Δ : List (Fm T n)) :
    gs ++ (g :: Δ) ⊆ (g :: gs) ++ Δ := by
  intro ψ h
  simp only [List.mem_append, List.mem_cons, or_assoc, or_left_comm] at h ⊢
  exact h

/-- Discharge a list of object-language hypotheses in its original order. -/
theorem of_context (φ : Fm T n) :
    ∀ (gs Δ : List (Fm T n)), ((gs ++ Δ) ⊢[Ax] φ) → (Δ ⊢[Ax] guarded gs φ)
  | [], _, h => h
  | g :: gs, Δ, h =>
    .impI (of_context φ gs (g :: Δ) (h.weaken (move_guard g gs Δ)))

/-- Recover a derivation under the guards from their implication chain. -/
theorem to_context (φ : Fm T n) :
    ∀ (gs Δ : List (Fm T n)), (Δ ⊢[Ax] guarded gs φ) → ((gs ++ Δ) ⊢[Ax] φ)
  | [], _, h => h
  | g :: gs, Δ, h =>
    (to_context φ gs (g :: Δ) (h.wk.impE Prf.hyp0)).weaken (restore_guard g gs Δ)

/-- Transport the conclusion while retaining the exact same guard list. -/
theorem map {gs Δ : List (Fm T n)} {φ ψ : Fm T n}
    (h : Δ ⊢[Ax] guarded gs φ) (step : (gs ++ Δ) ⊢[Ax] φ ⟶ ψ) :
    Δ ⊢[Ax] guarded gs ψ :=
  of_context ψ gs Δ (step.impE (to_context φ gs Δ h))

omit [Syn T] in
/-- Three guards retain their literal outer-to-inner order. -/
theorem three_guard_shape (φ ψ χ θ : Fm T n) :
    guarded [φ, ψ, χ] θ = (φ ⟶ ψ ⟶ χ ⟶ θ) := rfl

/-- Both guards are available in the reconstructed context. -/
theorem two_guards (φ ψ : Fm T n) (Γ : List (Fm T n)) :
    Γ ⊢[Ax] guarded [φ, ψ] (φ ⋏ ψ) :=
  of_context (φ ⋏ ψ) [φ, ψ] Γ (.andI Prf.hyp0 Prf.hyp1)

/-- A nonempty base context survives discharging and restoring two guards. -/
theorem keeps_base_context (φ ψ θ : Fm T n) (Γ : List (Fm T n)) :
    ([φ, ψ] ++ θ :: Γ) ⊢[Ax] θ :=
  to_context θ [φ, ψ] (θ :: Γ)
    (of_context θ [φ, ψ] (θ :: Γ) (Prf.hyp0.wk.wk))

#print axioms of_context
#print axioms to_context
#print axioms map
#print axioms two_guards
#print axioms keeps_base_context

end LeanProofs.ConciseIPRA.GuardedChains
