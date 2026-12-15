import Mathlib.Order.Zorn
import IPRADerivations.Core.LogicTactics

/-! Maximal consistent extensions at fixed free arity. All derivations
use a finite list of hypotheses. Even if a chain of extensions has
no last element, one member therefore supports any given proof. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.MaximalContexts

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {T : Set (Fm PTm n)} {φ : Fm PTm n}

def Uses (S : Set (Fm PTm n)) (Δ : List (Fm PTm n)) : Prop :=
  ∀ a ∈ Δ, a ∈ S

theorem prepend {Ω : Set (Fm PTm n)} {a : Fm PTm n} (ha : a ∈ Ω) (h : Uses Ω Γ) : Uses Ω (a :: Γ) := by
  simpa only [Uses,List.forall_mem_cons] using And.intro ha h

theorem item {Ω : Set (Fm PTm n)} (_ : Uses Ω Γ) (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i :=
  .hyp (List.get_mem _ _)

def Consistent (S : Set (Fm PTm n)) : Prop :=
  ∀ {Δ}, Uses S Δ → ¬ (Δ ⊢[PRAAx] Fm.bot)

theorem chain_support {C : Set (Set (Fm PTm n))} (chain : IsChain (· ⊆ ·) C)
    (live : C.Nonempty) (h : Uses (⋃₀ C) Γ) :
    ∃ s ∈ C, Uses s Γ := by
  induction Γ with
  | nil =>
    obtain ⟨s, hs⟩ := live
    exact ⟨s, hs, by simp [Uses]⟩
  | cons a Γ ih =>
    obtain ⟨s, hs, ha⟩ := Set.mem_sUnion.mp (h a List.mem_cons_self)
    obtain ⟨t, ht, rest⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have cmp : s ⊆ t ∨ t ⊆ s := by
      by_cases e : s = t
      · exact .inl e.subset
      exact chain hs ht e
    rcases cmp with sub | sub
    · exact ⟨t, ht, by simpa [Uses] using And.intro (sub ha) rest⟩
    · have keep : Uses s Γ := fun b hb => sub (rest b hb)
      exact ⟨s, hs, by simpa [Uses] using And.intro ha keep⟩

theorem extend (ok : Consistent T) :
    ∃ S, T ⊆ S ∧ Maximal Consistent S := by
  apply zorn_subset_nonempty {S | Consistent S} _ T ok
  intro C good chain live
  refine ⟨⋃₀ C, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
  intro Γ h
  obtain ⟨s, hs, use⟩ := chain_support chain live h
  exact good hs use

theorem refute (max : Maximal Consistent T) (h : φ ∉ T) :
    ∃ Δ, Uses T Δ ∧ (Δ ⊢[PRAAx] (φ ⟶ Fm.bot)) := by
  classical
  have bad : ¬ Consistent (insert φ T) := fun ok =>
    h (max.2 ok (Set.subset_insert _ _) (Set.mem_insert _ _))
  unfold Consistent at bad
  push Not at bad
  obtain ⟨Δ, use, bot⟩ := bad
  refine ⟨Δ.filter (· ≠ φ), ?_, .impI (bot.weaken ?_)⟩
  · intro a ha
    obtain ⟨mem, ne⟩ := List.mem_filter.mp ha
    exact (Set.mem_insert_iff.mp (use a mem)).resolve_left (of_decide_eq_true ne)
  · intro a ha
    by_cases e : a = φ
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, decide_eq_true e⟩)

#print axioms chain_support
#print axioms extend
#print axioms refute

#print axioms prepend
#print axioms item

end LeanProofs.IPRA.Foundations.MaximalContexts
