import IPRADerivations.Core.Order
import IPRADerivations.Core.Header

/-!
# Case analysis over the values of bounded terms

If every term `σ i` is provably bounded by the numeral `B`, it suffices to derive
`φ` under each assignment of numerals at most `B` to the terms. The individual
cases can use the assigned values in the metatheory.

`cases_num` splits one term. Iterating it over `m` terms gives `bounded_cases`
with `(B + 1)^m` branches. `BoundedDecision.bounded_decide` uses these branches
to prove term equations by evaluation.
-/

namespace LeanProofs.IPRA.Foundations.BoundedCases

open_ipra exports

set_option autoImplicit false

variable {n : ℕ}

/-- The bounded case split: from `c ≤ B` and `c = j ⟶ φ` for every `j ≤ B`, derive `φ`. -/
theorem cases_num (B : ℕ) {Γ : List (Fm PTm n)} {c : PTm n} {φ : Fm PTm n}
    (hc : Γ ⊢[PRAAx] le c (num B)) (k : ∀ j, j ≤ B → (Γ ⊢[PRAAx] (c ≐ num j) ⟶ φ)) :
    Γ ⊢[PRAAx] φ := by
  induction B generalizing Γ with
  | zero => exact .impE (k 0 le_rfl) ((monus_zero c).eqSymm.eqTrans hc)
  | succ B ih =>
    refine .orE (lt_or_eq_of_le hc) ?_ ?_
    · exact ih (Order.le_of_lt_succ Prf.hyp0) (fun j hj => (k j (by omega)).wk)
    · exact .impE (k (B + 1) le_rfl).wk Prf.hyp0

/-- A context that derives everything the context `Γ` derives. -/
def Extends (Γ Δ : List (Fm PTm n)) : Prop := ∀ ψ : Fm PTm n, (Γ ⊢[PRAAx] ψ) → (Δ ⊢[PRAAx] ψ)

theorem Extends.refl (Γ : List (Fm PTm n)) : Extends Γ Γ := fun _ h => h

theorem Extends.cons {Γ Δ : List (Fm PTm n)} (h : Extends Γ Δ) (χ : Fm PTm n) : Extends Γ (χ :: Δ) :=
  fun ψ hψ => (h ψ hψ).wk

/-- The induction behind `bounded_cases`: the terms with index `≥ j` are already fixed. -/
theorem cases_aux {m : ℕ} (B : ℕ) (σ : Fin m → PTm n) {Γ : List (Fm PTm n)} (φ : Fm PTm n)
    (k : ∀ ρ : Fin m → ℕ, (∀ i, ρ i ≤ B) → ∀ Δ : List (Fm PTm n), Extends Γ Δ →
      (∀ i, Δ ⊢[PRAAx] σ i ≐ num (ρ i)) → (Δ ⊢[PRAAx] φ)) :
    ∀ (j : ℕ), j ≤ m → ∀ (Δ : List (Fm PTm n)), Extends Γ Δ → ∀ (ρ : Fin m → ℕ), (∀ i, ρ i ≤ B) →
      (∀ i : Fin m, j ≤ i.val → (Δ ⊢[PRAAx] σ i ≐ num (ρ i))) →
      (∀ i, Δ ⊢[PRAAx] le (σ i) (num B)) → (Δ ⊢[PRAAx] φ)
  | 0, _, Δ, hΔ, ρ, hρ, hdet, _ => k ρ hρ Δ hΔ (fun i => hdet i (Nat.zero_le _))
  | j + 1, hj, Δ, hΔ, ρ, hρ, hdet, hle => by
    refine cases_num B (hle ⟨j, by omega⟩) (fun v hv => .impI ?_)
    refine cases_aux B σ φ k j (by omega) _ (hΔ.cons _) (fun i => if i.val = j then v else ρ i) ?_ ?_
      (fun i => (hle i).wk)
    · intro i
      split
      · exact hv
      · exact hρ i
    · intro i hi
      by_cases hij : i.val = j
      · have e : i = ⟨j, by omega⟩ := Fin.ext hij
        rw [ite_eq_left hij, e]
        exact Prf.hyp0
      · have hi' : j + 1 ≤ i.val := by omega
        simpa [hij] using (hdet i hi').wk

/-- Case analysis over the numeral values of terms `≤ B`. -/
theorem bounded_cases {m : ℕ} (B : ℕ) (σ : Fin m → PTm n) {Γ : List (Fm PTm n)} (φ : Fm PTm n)
    (hle : ∀ i, Γ ⊢[PRAAx] le (σ i) (num B))
    (k : ∀ ρ : Fin m → ℕ, (∀ i, ρ i ≤ B) → ∀ Δ : List (Fm PTm n), Extends Γ Δ →
      (∀ i, Δ ⊢[PRAAx] σ i ≐ num (ρ i)) → (Δ ⊢[PRAAx] φ)) : Γ ⊢[PRAAx] φ :=
  cases_aux B σ φ k m le_rfl Γ (Extends.refl Γ) (fun _ => 0) (fun _ => Nat.zero_le _)
    (fun i hi => absurd i.isLt (by omega)) hle

end LeanProofs.IPRA.Foundations.BoundedCases
