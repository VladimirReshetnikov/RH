import IPRADerivations.Foundations.BoundedDecision
import IPRADerivations.Foundations.NegativeTranslation

/-!
# Derivations from finite cases and a threshold

For a retained formula with one free variable, it suffices to prove the
numeral instances through a bound and give a classical PRA derivation
above the bound. Both the bound and those derivations may be existential.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.DerivationExistence

open_ipra
open NegativeTranslation (Retained CPRAAx retained_transfer lift_classical)

/-- The judgment is a proposition. Any case distinction of the metatheory is available. -/
theorem of_cases {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n} (P : Prop)
    (yes : P → (Γ ⊢[PRAAx] φ)) (no : ¬P → (Γ ⊢[PRAAx] φ)) : Γ ⊢[PRAAx] φ :=
  Classical.byCases yes no

/-- A parameter of the metatheory may be known only to exist. -/
theorem of_exists {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n} {α : Sort _} {P : α → Prop}
    (h : ∃ a, P a) (use : ∀ a, P a → (Γ ⊢[PRAAx] φ)) : Γ ⊢[PRAAx] φ :=
  h.elim use

variable {φ : Fm PTm 1}

/-- Under a numeral bound, derivability of the instances suffices for any formula. -/
theorem below (B : ℕ)
    (small : ∀ j, j ≤ B → (([] : List (Fm PTm 0)) ⊢[PRAAx] φ.subst (Syn.inst (num j))))
    {Γ : List (Fm PTm 1)} (h : Γ ⊢[PRAAx] le (var 0) (num B)) : Γ ⊢[PRAAx] φ := by
  refine BoundedDecision.cases_num B h fun j hj => .impI ?_
  have d := (small j hj).subst (Fin.elim0 : Fin 0 → PTm 1)
  rw [Fm.subst_subst] at d
  rw [← Fm.subst_id φ]
  refine Prf.eqSubst φ _ var ?_ (d.weaken (by simp))
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [Syn.inst_zero, PTm.subst_num]
  exact Prf.hyp0.eqSymm

/-- Negative translation is only needed for the part above the threshold. -/
theorem of_threshold (r : Retained φ) (B : ℕ)
    (small : ∀ j, j ≤ B → (([] : List (Fm PTm 0)) ⊢[PRAAx] φ.subst (Syn.inst (num j))))
    (large : ([] : List (Fm PTm 1)) ⊢[CPRAAx] le (num B) (var 0) ⟶ φ) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all φ := by
  have tail := retained_transfer (Γ := []) (fun _ h => nomatch h) (.imp (.qf (le_QF _ _)) r) large
  exact .allI (.orE (le_total (var 0) (num B)) (below B small Prf.hyp0)
    (.impE tail.wk Prf.hyp0))

/-- The finite and eventual conditions together characterize derivability. -/
theorem derivable_iff_threshold (r : Retained φ) :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all φ) ↔
      ∃ B : ℕ, (∀ j, j ≤ B → (([] : List (Fm PTm 0)) ⊢[PRAAx] φ.subst (Syn.inst (num j)))) ∧
        (([] : List (Fm PTm 1)) ⊢[CPRAAx] le (num B) (var 0) ⟶ φ) :=
  ⟨fun h => ⟨0, fun j _ => .allE (num j) h, lift_classical (.impI h.allOpen.wk)⟩,
   fun ⟨B, small, large⟩ => of_threshold r B small large⟩

#print axioms below
#print axioms of_threshold
#print axioms derivable_iff_threshold

end LeanProofs.IPRA.Foundations.DerivationExistence
