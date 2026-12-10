import ConciseIPRA.Deduction

/-!
# Reusable implication-chain / context adapters

Generalizes implication chains `g₁ ⟶ g₂ ⟶ … ⟶ φ` (`guarded gs φ`) and the two context adapters
`of_context` / `to_context` to every object language and theory, preserving literal guard order.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GuardedChains

open LeanProofs.ConciseIPRA
open scoped Fm

variable {T : ℕ → Type} [Syn T] {Ax : Theory T} {n : ℕ}

/-- The implication chain `g₁ ⟶ g₂ ⟶ … ⟶ φ`. -/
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

end LeanProofs.IPRA.Foundations.GuardedChains
