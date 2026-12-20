import ConciseIPRA.Deduction
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

/-!
# Maximal consistent sets for an arbitrary theory

A proof uses a finite list of hypotheses. Each chain of consistent sets
therefore has a consistent union. This works at fixed free arity in both
the original language and the language extended by Henkin constants.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.MaximalContexts.General

open LeanProofs.ConciseIPRA
open scoped Fm

section Lists

variable {α : Type} {S : Set α} {Γ : List α}

def Uses (S : Set α) (Γ : List α) : Prop := ∀ a ∈ Γ, a ∈ S

theorem chain_support {C : Set (Set α)} (chain : IsChain (· ⊆ ·) C)
    (live : C.Nonempty) (h : Uses (⋃₀ C) Γ) : ∃ s ∈ C, Uses s Γ := by
  obtain ⟨s, hs, keep⟩ := chain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion
    live Γ.finite_toSet (fun {_} ha => h _ ha)
  exact ⟨s, hs, fun _ ha => keep ha⟩

/-- Collect the assumptions in S and leave the extra formula at the head. -/
theorem split_insert_context {a : α} (use : Uses (insert a S) Γ) :
    ∃ Δ, Uses S Δ ∧ Γ ⊆ a :: Δ := by
  classical
  refine ⟨Γ.filter (· ≠ a), ?_, ?_⟩
  · intro b hb
    obtain ⟨mem, ne⟩ := List.mem_filter.mp hb
    exact (Set.mem_insert_iff.mp (use b mem)).resolve_left (of_decide_eq_true ne)
  · intro b hb
    by_cases e : b = a
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hb, decide_eq_true e⟩)

end Lists

variable {T : ℕ → Type} [Syn T] {n : ℕ} {Γ : List (Fm T n)} {S : Set (Fm T n)} {φ : Fm T n}

def Consistent (Ax : Theory T) (S : Set (Fm T n)) : Prop :=
  ∀ {Δ}, Uses S Δ → ¬ (Δ ⊢[Ax] Fm.bot)

variable {Ax : Theory T}

theorem consistent_sUnion {C : Set (Set (Fm T n))} (chain : IsChain (· ⊆ ·) C)
    (live : C.Nonempty) (ok : ∀ s ∈ C, Consistent Ax s) : Consistent Ax (⋃₀ C) := by
  intro Δ use
  obtain ⟨s, hs, keep⟩ := chain_support chain live use
  exact ok s hs keep

theorem extend (ok : Consistent Ax S) :
    ∃ U, S ⊆ U ∧ Maximal (Consistent Ax) U := by
  apply zorn_subset_nonempty {U | Consistent Ax U} _ S ok
  intro C good chain live
  exact ⟨⋃₀ C, consistent_sUnion chain live good, fun s hs => Set.subset_sUnion_of_mem hs⟩

theorem refute (max : Maximal (Consistent Ax) S) (h : φ ∉ S) :
    ∃ Δ, Uses S Δ ∧ (Δ ⊢[Ax] (φ ⟶ Fm.bot)) := by
  by_contra denied
  refine h (max.2 ?_ (Set.subset_insert φ S) (Set.mem_insert _ _))
  intro Δ use bot
  obtain ⟨Ω, keep, sub⟩ := split_insert_context use
  exact denied ⟨Ω, keep, .impI (bot.weaken sub)⟩

theorem close (max : Maximal (Consistent Ax) S) (use : Uses S Γ)
    (proof : Γ ⊢[Ax] φ) : φ ∈ S := by
  by_contra h
  obtain ⟨Δ, keep, denied⟩ := refute max h
  refine max.1 (Δ := Γ ++ Δ) ?_ (.impE (denied.weaken (by simp)) (proof.weaken (by simp)))
  intro a ha
  exact (List.mem_append.mp ha).elim (use a) (keep a)

theorem decide_formula (max : Maximal (Consistent Ax) S) (a : Fm T n) :
    a ∈ S ∨ (a ⟶ Fm.bot) ∈ S := by
  by_cases h : a ∈ S
  · exact .inl h
  obtain ⟨Δ, keep, denied⟩ := refute max h
  exact .inr (close max keep denied)

theorem split (max : Maximal (Consistent Ax) S) {a b : Fm T n} (h : (a ⋎ b) ∈ S) :
    a ∈ S ∨ b ∈ S := by
  rcases decide_formula max a with ha | na
  · exact .inl ha
  refine .inr (close max (Γ := [a ⋎ b, a ⟶ Fm.bot]) (by simp [Uses, h, na]) ?_)
  exact .orE Prf.hyp0 (.botE _ (.impE Prf.hyp1.wk Prf.hyp0)) Prf.hyp0

end LeanProofs.IPRA.Foundations.MaximalContexts.General
