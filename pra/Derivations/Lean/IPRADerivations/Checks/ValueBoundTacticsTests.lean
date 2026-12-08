import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.ValueBoundTactics

/-!
# Regression Tests for `ValueBoundTactics`

Exercises all five tactics and negative failure tests:
* `ipra_val_pos`
* `ipra_val_congr`
* `ipra_val_mono`
* `ipra_val_chain`
* `ipra_val_bound`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Analysis.ValueBoundTactics.Tests

open_ipra
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add productDenominator)
open LeanProofs.IPRA.Analysis.RationalValueBounds (crossLeft upper radius negate)

open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)

section Wrappers

namespace LocalScale
private def scale {n : ℕ} (k : PTm n) : PTm n := pw two k
end LocalScale

private def localNamedAt {n : ℕ} (a b A B : PTm n) : Fm PTm n := upper a b A B
private def localWrapNum {n : ℕ} (x : PTm n) : PTm n := num 3 + x

end Wrappers

/-! ## 1. `ipra_val_pos` Tests -/

private theorem val_pos_tests {n : ℕ} {Γ : List (Fm PTm n)}
    (a b c p q v u₁ u₂ z : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hK : Γ ⊢[PRAAx] le (num 4) q)
    (hlt : Γ ⊢[PRAAx] lt zero u₁) (heq : Γ ⊢[PRAAx] u₂ ≐ succ v)
    (hpack : Γ ⊢[PRAAx] le one c ⋏ le c v) :
    (Γ ⊢[PRAAx] le one (denominatorOf a * (productDenominator a b * (num 8 * (succ q + p))))) ∧
    (Γ ⊢[PRAAx] le one (LocalScale.scale v * (pw p v * (u₁ * (u₂ * (q * v)))))) ∧
    (Γ ⊢[PRAAx] lt zero (localWrapNum z)) := by
  refine ⟨?_, ?_, ?_⟩
  · ipra_val_pos
  · ipra_val_pos
  · ipra_val_pos using [localWrapNum]

private theorem val_pos_negative {n : ℕ} {Γ : List (Fm PTm n)} (a B : PTm n)
    (_ : Γ ⊢[PRAAx] le one B) : (Γ ⊢[PRAAx] le one (B * a)) → True := by
  fail_if_success have _ : Γ ⊢[PRAAx] le one (B * a) := by ipra_val_pos
  exact fun _ => trivial

/-! ## 2. `ipra_val_congr` Tests -/

private theorem val_congr_tests {n : ℕ} {Γ : List (Fm PTm n)}
    (a a' b b' S A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] a' ≐ a) (hb : Γ ⊢[PRAAx] b ≐ b')
    (hu : Γ ⊢[PRAAx] upper a b (S * A) (S * B))
    (hr : Γ ⊢[PRAAx] radius a b A B) :
    (Γ ⊢[PRAAx] localNamedAt a' b' A B) ∧
    (Γ ⊢[PRAAx] radius b' a' (A + zero) B) ∧
    (Γ ⊢[PRAAx] upper b a A B) ∧
    (Γ ⊢[PRAAx] upper (negate b') (negate a') A B) ∧
    (Γ ⊢[PRAAx] radius (negate a') (negate b') A B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ipra_val_congr hu using [localNamedAt]
  · ipra_val_congr hr
  · ipra_val_congr hr
  · ipra_val_congr hr
  · ipra_val_congr hr

set_option linter.unusedVariables false in
private theorem val_congr_unnegate_and_fail {n : ℕ} {Γ : List (Fm PTm n)}
    (a b c A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hu1 : Γ ⊢[PRAAx] upper (negate (negate a)) (negate (negate b)) A B)
    (hu2 : Γ ⊢[PRAAx] upper (negate a) b A B)
    (hc : Γ ⊢[PRAAx] upper a b (c * A) (c * B)) :
    (Γ ⊢[PRAAx] upper a b A B) ∧
    (Γ ⊢[PRAAx] upper (negate b) a A B) ∧
    True := by
  refine ⟨?_, ?_, ?_⟩
  · ipra_val_congr hu1
  · ipra_val_congr hu2
  · fail_if_success have _ : Γ ⊢[PRAAx] upper a b A B := by ipra_val_congr hc
    trivial

set_option linter.unusedVariables false in
private theorem val_congr_mismatch_negative {n : ℕ} {Γ Δ : List (Fm PTm n)}
    (a b A B : PTm n) (h : Δ ⊢[PRAAx] upper a b A B) :
    (Γ ⊢[PRAAx] upper a b A B) → True := by
  fail_if_success have _ : Γ ⊢[PRAAx] upper a b A B := by ipra_val_congr h
  exact fun _ => trivial

/-! ## 3. `ipra_val_mono` Tests -/

private theorem val_mono_tests {n : ℕ} {Γ : List (Fm PTm n)}
    (a b A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hDB : Γ ⊢[PRAAx] le D B) (hAC : Γ ⊢[PRAAx] le A C)
    (hAD : Γ ⊢[PRAAx] le (A * D) (two * B))
    (hu : Γ ⊢[PRAAx] upper a b A B)
    (hr : Γ ⊢[PRAAx] radius a b A B)
    (h0 : Γ ⊢[PRAAx] upper a b zero B)
    (hord : Γ ⊢[PRAAx] le (crossLeft a b) (crossLeft b a)) :
    (Γ ⊢[PRAAx] upper a b C B) ∧
    (Γ ⊢[PRAAx] upper a b A D) ∧
    (Γ ⊢[PRAAx] upper a b two D) ∧
    (Γ ⊢[PRAAx] radius b a C D) ∧
    (Γ ⊢[PRAAx] le (crossLeft a b) (crossLeft b a)) ∧
    (Γ ⊢[PRAAx] upper a b A B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ipra_val_mono hu
  · ipra_val_mono hu
  · ipra_val_mono hu
  · ipra_val_mono hr with [le_mul_mono hAC hDB]
  · ipra_val_mono h0
  · ipra_val_mono hord

set_option linter.unusedVariables false in
private theorem val_mono_negative {n : ℕ} {Γ : List (Fm PTm n)}
    (a b B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hu : Γ ⊢[PRAAx] upper a b two B) :
    True := by
  fail_if_success have _ : Γ ⊢[PRAAx] upper a b one B := by ipra_val_mono hu
  trivial

/-! ## 4. `ipra_val_chain` Tests -/

private theorem val_chain_tests {n : ℕ} {Γ : List (Fm PTm n)}
    (a b b' c d A B C D S : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (hb : Γ ⊢[PRAAx] b ≐ b')
    (ho1 : Γ ⊢[PRAAx] le (crossLeft a b) (crossLeft b a))
    (h1 : Γ ⊢[PRAAx] upper b' c A (B * S))
    (h2 : Γ ⊢[PRAAx] radius c d C (D * S))
    (hSame1 : Γ ⊢[PRAAx] upper a b A B)
    (hSame2 : Γ ⊢[PRAAx] upper b c C B) :
    (Γ ⊢[PRAAx] radius a a A B) ∧
    (Γ ⊢[PRAAx] upper a a A B) ∧
    (Γ ⊢[PRAAx] upper a c (A + C) B) ∧
    (Γ ⊢[PRAAx] upper a d (A * D + C * B) ((B * D) * S)) ∧
    True := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ipra_val_chain []
  · ipra_val_chain []
  · ipra_val_chain [hSame1, hSame2]
  · ipra_val_chain [ho1, hb, h1, h2]
  · fail_if_success have _ : Γ ⊢[PRAAx] upper a d C D := by ipra_val_chain [hSame1, h2]
    trivial

/-! ## 5. `ipra_val_bound` Tests -/

private theorem val_bound_tests {n : ℕ} {Γ : List (Fm PTm n)}
    (a b c d A B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (hab : Γ ⊢[PRAAx] upper a b A B)
    (hba : Γ ⊢[PRAAx] upper b a C B) (hCA : Γ ⊢[PRAAx] le C A)
    (hcd : Γ ⊢[PRAAx] upper c d C B)
    (hord : Γ ⊢[PRAAx] le (crossLeft c d) (crossLeft d c)) :
    (Γ ⊢[PRAAx] radius a b A B) ∧
    (Γ ⊢[PRAAx] upper (add a c) (add b d) (A + C) B) ∧
    (Γ ⊢[PRAAx] upper (add a c) (add b d) A B) ∧
    (Γ ⊢[PRAAx] upper (negate b) (negate a) A B) ∧
    (Γ ⊢[PRAAx] upper a b (A + B) B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ipra_val_bound with [hab, hba]
  · ipra_val_bound with [hab, hcd]
  · ipra_val_bound with [hab, hord]
  · ipra_val_bound with [hab]
  · ipra_val_bound with [hab]

set_option linter.unusedVariables false in
private theorem val_bound_negative {n : ℕ} {Γ : List (Fm PTm n)}
    (a b A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hab : Γ ⊢[PRAAx] upper a b A B) :
    True := by
  fail_if_success have _ : Γ ⊢[PRAAx] radius a b A B := by ipra_val_bound with [hab]
  trivial

end LeanProofs.IPRA.Analysis.ValueBoundTactics.Tests
