import IPRADerivations.Core.Evaluation
import IPRADerivations.Core.Pairing
import IPRADerivations.Core.Signum
import IPRADerivations.Core.Header
import IPRADerivations.Foundations.BoundedCases

/-!
# Bounded decision of equations between terms

Suppose `s = t` holds at every valuation of `m` variables by numerals at most `B`.
Given terms `σ i` provably bounded by `B`, `bounded_decide` derives `s[σ] = t[σ]` in iPRA.

`BoundedCases.bounded_cases` assigns the variables one numeral at a time.
In each of the `(B + 1)^m` branches, `decide_at` turns the equality of the
evaluated terms into a derivation using `eval_eq`.

`bounded_decide_list` checks the explicit list `vals m B`, so that Lean's
`decide` can discharge the evaluation premise for concrete inputs.
-/

namespace LeanProofs.IPRA.Foundations.BoundedDecision

open_ipra exports

variable {n : ℕ}

export LeanProofs.IPRA.Order (le_of_lt_succ)
export LeanProofs.IPRA.Foundations.BoundedCases (cases_num)

/-- If `σ i = num (ρ i)` and the two sides have the same value at `ρ`, then `s[σ] = t[σ]`. -/
theorem decide_at {m : ℕ} {Γ : List (Fm PTm n)} (s t : PTm m) (σ : Fin m → PTm n)
    (ρ : Fin m → ℕ) (hσ : ∀ i, Γ ⊢[PRAAx] σ i ≐ num (ρ i)) (h : PTm.ev ρ s = PTm.ev ρ t) :
    Γ ⊢[PRAAx] Syn.subst σ s ≐ Syn.subst σ t := by
  have c₁ := Prf.eqCongr (Γ := Γ) s (σ := σ) (σ' := fun i => num (ρ i)) hσ
  have c₂ := Prf.eqCongr (Γ := Γ) t (σ := σ) (σ' := fun i => num (ρ i)) hσ
  exact c₁.eqTrans ((eval_eq ρ s t h).eqTrans c₂.eqSymm)

/-- Bounded decision: if `s = t` holds at every valuation by numerals `≤ B`, then iPRA derives
`s[σ] = t[σ]` whenever every `σ i ≤ B`. -/
theorem bounded_decide {m : ℕ} (B : ℕ) (s t : PTm m)
    (h : ∀ ρ : Fin m → ℕ, (∀ i, ρ i ≤ B) → PTm.ev ρ s = PTm.ev ρ t)
    {Γ : List (Fm PTm n)} (σ : Fin m → PTm n) (hle : ∀ i, Γ ⊢[PRAAx] le (σ i) (num B)) :
    Γ ⊢[PRAAx] Syn.subst σ s ≐ Syn.subst σ t :=
  BoundedCases.bounded_cases B σ _ hle fun ρ hρ _ _ hσ =>
    decide_at s t σ ρ hσ (h ρ hρ)

/-- The valuations of `m` variables by numerals `≤ B`, as a list. -/
def vals : (m : ℕ) → ℕ → List (Fin m → ℕ)
  | 0, _ => [Fin.elim0]
  | m + 1, B => (List.range (B + 1)).flatMap (fun j => (vals m B).map (fun ρ => Fin.cons j ρ))

theorem mem_vals : ∀ (m B : ℕ) (ρ : Fin m → ℕ), (∀ i, ρ i ≤ B) → ρ ∈ vals m B
  | 0, _, ρ, _ => by
    have e : ρ = Fin.elim0 := funext fun i => i.elim0
    simp [vals, e]
  | m + 1, B, ρ, hρ => by
    simp only [vals, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨ρ 0, by have := hρ 0; omega, Fin.tail ρ, mem_vals m B _ (fun i => hρ _), ?_⟩
    exact Fin.cons_self_tail ρ

/-- `bounded_decide` with the hypothesis as a Boolean check over the list `vals m B`, so that it
can be discharged by `decide`. -/
theorem bounded_decide_list {m : ℕ} (B : ℕ) (s t : PTm m)
    (h : (vals m B).all (fun ρ => PTm.ev ρ s == PTm.ev ρ t) = true)
    {Γ : List (Fm PTm n)} (σ : Fin m → PTm n) (hle : ∀ i, Γ ⊢[PRAAx] le (σ i) (num B)) :
    Γ ⊢[PRAAx] Syn.subst σ s ≐ Syn.subst σ t := by
  refine bounded_decide B s t (fun ρ hρ => ?_) σ hle
  have hm := List.all_eq_true.mp h ρ (mem_vals m B ρ hρ)
  simpa using hm

/-! ## Example: the door count of a coloured triangle

The simplex step of the Sperner parity lemma (`thm:sperner` of `topology/dimension_invariance_ipra`)
for `d = 2`, by `bounded_decide_list` and `decide` over the `27` colourings: for colours
`c₀, c₁, c₂ ∈ {0, 1, 2}`, with `full = [the colours are 0, 1, 2]` and `doors` the number of edges
coloured `{0, 1}`, `doors + full = 2 sg(doors)`, so `doors ≡ full (mod 2)`. -/

section DoorExample

/-- `[c_i = k]` over the colour variables `0, 1, 2`. -/
def ek (i : Fin 3) (k : ℕ) : PTm 3 := eqb (var i) (num k)

/-- The number of vertices of colour `k`. -/
def cnt (k : ℕ) : PTm 3 := ek 0 k + ek 1 k + ek 2 k

/-- The triangle is full: each colour `0, 1, 2` occurs once. -/
def full₃ : PTm 3 := eqb (cnt 0) (num 1) * eqb (cnt 1) (num 1) * eqb (cnt 2) (num 1)

/-- The edge opposite vertex `t` is a door: its colours are `0` and `1`. -/
def door (t : Fin 3) : PTm 3 :=
  eqb (monus (cnt 0) (ek t 0)) (num 1) * eqb (monus (cnt 1) (ek t 1)) (num 1)

/-- The number of doors. -/
def doors₃ : PTm 3 := door 0 + door 1 + door 2

/-- The door count of a coloured triangle: `doors + full = 2 sg(doors)` for colours `≤ 2`. -/
theorem triangle_doors {Γ : List (Fm PTm n)} (c : Fin 3 → PTm n)
    (hc : ∀ i, Γ ⊢[PRAAx] le (c i) (num 2)) :
    Γ ⊢[PRAAx] Syn.subst c (doors₃ + full₃) ≐ Syn.subst c (num 2 * Signum.sg doors₃) :=
  bounded_decide_list 2 _ _ (by decide) c hc

end DoorExample

end LeanProofs.IPRA.Foundations.BoundedDecision
