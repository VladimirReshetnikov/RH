import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.Pairing

/-!
# Regression suite for `Core/CongruenceTactic`

Standalone positive and negative regression checks covering:
* `ipra_congr` with `Matrix.cons_val` at arities 0, 1, 5, 6, 11, 12, 13, 20 on
  position-sensitive (weighted) templates, both with `using` omitted and `using []`;
* `ipra_congr_app` for function applications, argument order and arity mismatches.
* wildcard `.eqRefl _` and all-metavar proof lists, inferred template arities,
  explicit `using` unfolding, symbolic `Fin` indices, hygiene against local `tm` / `step`,
  and legacy `vec*` helpers;
* `eqPairOf`, `eqSubstPairs`, `eqSubstPairs_of_eq`, and `ipra_eqSubsts` across arities 0, 1, 2, 10,
  including quantified formulas, multi-arg/projection `from` expressions, hygiene against local `φm`,
  and negative checks for wrong counts, misaligned formulas, frozen-slot changes, and non-proofs.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.CongruenceTacticTests

open_ipra

section Helpers

private def opaqueF {n : ℕ} (x : PTm n) : PTm n := x + x

@[simp] private theorem subst_opaqueF {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (opaqueF x) = opaqueF (Syn.subst σ x) := by
  simp [opaqueF]

private def wrappedAdd {n : ℕ} (x y : PTm n) : PTm n := x + y

private def manualF {n : ℕ} (x y : PTm n) : PTm n := x * x + y

private theorem subst_manualF {n m : ℕ} (σ : Fin n → PTm m) (x y : PTm n) :
    Syn.subst σ (manualF x y) = manualF (Syn.subst σ x) (Syn.subst σ y) := by
  simp [manualF]

private def pred2 {n : ℕ} (x y : PTm n) : Fm PTm n := x ≐ y

private theorem subst_pred2 {n m : ℕ} (σ : Fin n → PTm m) (x y : PTm n) :
    (pred2 x y).subst σ = pred2 (Syn.subst σ x) (Syn.subst σ y) := by
  simp [pred2]

private def pred10 {n : ℕ} (d A B x q r p t C D : PTm n) : Fm PTm n :=
  (d + A + B + x) ≐ (q + r + p + t + C + D)

private theorem subst_pred10 {n m : ℕ} (σ : Fin n → PTm m) (d A B x q r p t C D : PTm n) :
    (pred10 d A B x q r p t C D).subst σ =
      pred10 (Syn.subst σ d) (Syn.subst σ A) (Syn.subst σ B) (Syn.subst σ x)
        (Syn.subst σ q) (Syn.subst σ r) (Syn.subst σ p) (Syn.subst σ t)
        (Syn.subst σ C) (Syn.subst σ D) := by
  simp [pred10]

end Helpers

/-! ## `ipra_congr`: position-sensitive arities 0, 1, 5, 6, 12, 13, 20 -/

theorem congr_arity0 {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] (zero : PTm n) ≐ zero := by
  ipra_congr (zero : PTm 0) with []

private example {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] (zero : PTm n) ≐ zero := by
  ipra_congr (zero : PTm 0) with [] using []

theorem congr_arity1 {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (PTm.num 2 * a) ≐ (PTm.num 2 * b) := by
  ipra_congr (PTm.num 2 * var 0 : PTm 1) with [h]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (PTm.num 2 * a) ≐ (PTm.num 2 * b) := by
  ipra_congr (PTm.num 2 * var 0 : PTm 1) with [h] using []

theorem congr_arity5 {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 : PTm 5)
    with [h0, h1, h2, h3, h4]

private example {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 : PTm 5)
    with [h0, h1, h2, h3, h4] using []

theorem congr_arity6 {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) (h5 : Γ ⊢[PRAAx] x5 ≐ y5) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4 + PTm.num 6 * x5) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4 + PTm.num 6 * y5) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 +
      PTm.num 6 * var 5 : PTm 6)
    with [h0, h1, h2, h3, h4, h5]

private example {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) (h5 : Γ ⊢[PRAAx] x5 ≐ y5) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4 + PTm.num 6 * x5) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4 + PTm.num 6 * y5) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 +
      PTm.num 6 * var 5 : PTm 6)
    with [h0, h1, h2, h3, h4, h5] using []

theorem congr_arity12 {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) (h5 : Γ ⊢[PRAAx] x5 ≐ y5)
    (h6 : Γ ⊢[PRAAx] x6 ≐ y6) (h7 : Γ ⊢[PRAAx] x7 ≐ y7) (h8 : Γ ⊢[PRAAx] x8 ≐ y8)
    (h9 : Γ ⊢[PRAAx] x9 ≐ y9) (h10 : Γ ⊢[PRAAx] x10 ≐ y10) (h11 : Γ ⊢[PRAAx] x11 ≐ y11) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4 + PTm.num 6 * x5 +
       PTm.num 7 * x6 + PTm.num 8 * x7 + PTm.num 9 * x8 + PTm.num 10 * x9 + PTm.num 11 * x10 +
       PTm.num 12 * x11) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4 + PTm.num 6 * y5 +
       PTm.num 7 * y6 + PTm.num 8 * y7 + PTm.num 9 * y8 + PTm.num 10 * y9 + PTm.num 11 * y10 +
       PTm.num 12 * y11) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 +
     PTm.num 6 * var 5 + PTm.num 7 * var 6 + PTm.num 8 * var 7 + PTm.num 9 * var 8 +
     PTm.num 10 * var 9 + PTm.num 11 * var 10 + PTm.num 12 * var 11 : PTm 12)
    with [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem congr_arity13 {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) (h5 : Γ ⊢[PRAAx] x5 ≐ y5)
    (h6 : Γ ⊢[PRAAx] x6 ≐ y6) (h7 : Γ ⊢[PRAAx] x7 ≐ y7) (h8 : Γ ⊢[PRAAx] x8 ≐ y8)
    (h9 : Γ ⊢[PRAAx] x9 ≐ y9) (h10 : Γ ⊢[PRAAx] x10 ≐ y10) (h11 : Γ ⊢[PRAAx] x11 ≐ y11)
    (h12 : Γ ⊢[PRAAx] x12 ≐ y12) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4 + PTm.num 6 * x5 +
       PTm.num 7 * x6 + PTm.num 8 * x7 + PTm.num 9 * x8 + PTm.num 10 * x9 + PTm.num 11 * x10 +
       PTm.num 12 * x11 + PTm.num 13 * x12) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4 + PTm.num 6 * y5 +
       PTm.num 7 * y6 + PTm.num 8 * y7 + PTm.num 9 * y8 + PTm.num 10 * y9 + PTm.num 11 * y10 +
       PTm.num 12 * y11 + PTm.num 13 * y12) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 +
     PTm.num 6 * var 5 + PTm.num 7 * var 6 + PTm.num 8 * var 7 + PTm.num 9 * var 8 +
     PTm.num 10 * var 9 + PTm.num 11 * var 10 + PTm.num 12 * var 11 + PTm.num 13 * var 12 : PTm 13)
    with [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private example {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) (h5 : Γ ⊢[PRAAx] x5 ≐ y5)
    (h6 : Γ ⊢[PRAAx] x6 ≐ y6) (h7 : Γ ⊢[PRAAx] x7 ≐ y7) (h8 : Γ ⊢[PRAAx] x8 ≐ y8)
    (h9 : Γ ⊢[PRAAx] x9 ≐ y9) (h10 : Γ ⊢[PRAAx] x10 ≐ y10) (h11 : Γ ⊢[PRAAx] x11 ≐ y11)
    (h12 : Γ ⊢[PRAAx] x12 ≐ y12) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4 + PTm.num 6 * x5 +
       PTm.num 7 * x6 + PTm.num 8 * x7 + PTm.num 9 * x8 + PTm.num 10 * x9 + PTm.num 11 * x10 +
       PTm.num 12 * x11 + PTm.num 13 * x12) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4 + PTm.num 6 * y5 +
       PTm.num 7 * y6 + PTm.num 8 * y7 + PTm.num 9 * y8 + PTm.num 10 * y9 + PTm.num 11 * y10 +
       PTm.num 12 * y11 + PTm.num 13 * y12) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 +
     PTm.num 6 * var 5 + PTm.num 7 * var 6 + PTm.num 8 * var 7 + PTm.num 9 * var 8 +
     PTm.num 10 * var 9 + PTm.num 11 * var 10 + PTm.num 12 * var 11 + PTm.num 13 * var 12 : PTm 13)
    with [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] using []

theorem congr_arity20 {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
     y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) (h5 : Γ ⊢[PRAAx] x5 ≐ y5)
    (h6 : Γ ⊢[PRAAx] x6 ≐ y6) (h7 : Γ ⊢[PRAAx] x7 ≐ y7) (h8 : Γ ⊢[PRAAx] x8 ≐ y8)
    (h9 : Γ ⊢[PRAAx] x9 ≐ y9) (h10 : Γ ⊢[PRAAx] x10 ≐ y10) (h11 : Γ ⊢[PRAAx] x11 ≐ y11)
    (h12 : Γ ⊢[PRAAx] x12 ≐ y12) (h13 : Γ ⊢[PRAAx] x13 ≐ y13) (h14 : Γ ⊢[PRAAx] x14 ≐ y14)
    (h15 : Γ ⊢[PRAAx] x15 ≐ y15) (h16 : Γ ⊢[PRAAx] x16 ≐ y16) (h17 : Γ ⊢[PRAAx] x17 ≐ y17)
    (h18 : Γ ⊢[PRAAx] x18 ≐ y18) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4 + PTm.num 6 * x5 +
       PTm.num 7 * x6 + PTm.num 8 * x7 + PTm.num 9 * x8 + PTm.num 10 * x9 + PTm.num 11 * x10 +
       PTm.num 12 * x11 + PTm.num 13 * x12 + PTm.num 14 * x13 + PTm.num 15 * x14 + PTm.num 16 * x15 +
       PTm.num 17 * x16 + PTm.num 18 * x17 + PTm.num 19 * x18 + PTm.num 20 * x19) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4 + PTm.num 6 * y5 +
       PTm.num 7 * y6 + PTm.num 8 * y7 + PTm.num 9 * y8 + PTm.num 10 * y9 + PTm.num 11 * y10 +
       PTm.num 12 * y11 + PTm.num 13 * y12 + PTm.num 14 * y13 + PTm.num 15 * y14 + PTm.num 16 * y15 +
       PTm.num 17 * y16 + PTm.num 18 * y17 + PTm.num 19 * y18 + PTm.num 20 * x19) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 +
     PTm.num 6 * var 5 + PTm.num 7 * var 6 + PTm.num 8 * var 7 + PTm.num 9 * var 8 +
     PTm.num 10 * var 9 + PTm.num 11 * var 10 + PTm.num 12 * var 11 + PTm.num 13 * var 12 +
     PTm.num 14 * var 13 + PTm.num 15 * var 14 + PTm.num 16 * var 15 + PTm.num 17 * var 16 +
     PTm.num 18 * var 17 + PTm.num 19 * var 18 + PTm.num 20 * var 19 : PTm 20)
    with [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, .eqRefl _]

private example {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
     y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) (h5 : Γ ⊢[PRAAx] x5 ≐ y5)
    (h6 : Γ ⊢[PRAAx] x6 ≐ y6) (h7 : Γ ⊢[PRAAx] x7 ≐ y7) (h8 : Γ ⊢[PRAAx] x8 ≐ y8)
    (h9 : Γ ⊢[PRAAx] x9 ≐ y9) (h10 : Γ ⊢[PRAAx] x10 ≐ y10) (h11 : Γ ⊢[PRAAx] x11 ≐ y11)
    (h12 : Γ ⊢[PRAAx] x12 ≐ y12) (h13 : Γ ⊢[PRAAx] x13 ≐ y13) (h14 : Γ ⊢[PRAAx] x14 ≐ y14)
    (h15 : Γ ⊢[PRAAx] x15 ≐ y15) (h16 : Γ ⊢[PRAAx] x16 ≐ y16) (h17 : Γ ⊢[PRAAx] x17 ≐ y17)
    (h18 : Γ ⊢[PRAAx] x18 ≐ y18) (h19 : Γ ⊢[PRAAx] x19 ≐ y19) :
    Γ ⊢[PRAAx]
      (x0 + PTm.num 2 * x1 + PTm.num 3 * x2 + PTm.num 4 * x3 + PTm.num 5 * x4 + PTm.num 6 * x5 +
       PTm.num 7 * x6 + PTm.num 8 * x7 + PTm.num 9 * x8 + PTm.num 10 * x9 + PTm.num 11 * x10 +
       PTm.num 12 * x11 + PTm.num 13 * x12 + PTm.num 14 * x13 + PTm.num 15 * x14 + PTm.num 16 * x15 +
       PTm.num 17 * x16 + PTm.num 18 * x17 + PTm.num 19 * x18 + PTm.num 20 * x19) ≐
      (y0 + PTm.num 2 * y1 + PTm.num 3 * y2 + PTm.num 4 * y3 + PTm.num 5 * y4 + PTm.num 6 * y5 +
       PTm.num 7 * y6 + PTm.num 8 * y7 + PTm.num 9 * y8 + PTm.num 10 * y9 + PTm.num 11 * y10 +
       PTm.num 12 * y11 + PTm.num 13 * y12 + PTm.num 14 * y13 + PTm.num 15 * y14 + PTm.num 16 * y15 +
       PTm.num 17 * y16 + PTm.num 18 * y17 + PTm.num 19 * y18 + PTm.num 20 * y19) := by
  ipra_congr
    (var 0 + PTm.num 2 * var 1 + PTm.num 3 * var 2 + PTm.num 4 * var 3 + PTm.num 5 * var 4 +
     PTm.num 6 * var 5 + PTm.num 7 * var 6 + PTm.num 8 * var 7 + PTm.num 9 * var 8 +
     PTm.num 10 * var 9 + PTm.num 11 * var 10 + PTm.num 12 * var 11 + PTm.num 13 * var 12 +
     PTm.num 14 * var 13 + PTm.num 15 * var 14 + PTm.num 16 * var 15 + PTm.num 17 * var 16 +
     PTm.num 18 * var 17 + PTm.num 19 * var 18 + PTm.num 20 * var 19 : PTm 20)
    with [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19] using []

/-! ## `ipra_congr`: wildcards, unfolding, symbolic indices, hygiene, legacy helpers, negative checks -/

theorem congr_arity11_wildcard {n : ℕ} {Γ : List (Fm PTm n)}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y0 y1 y2 y3 y4 y6 y7 y8 y9 y10 : PTm n)
    (h0 : Γ ⊢[PRAAx] x0 ≐ y0) (h1 : Γ ⊢[PRAAx] x1 ≐ y1) (h2 : Γ ⊢[PRAAx] x2 ≐ y2)
    (h3 : Γ ⊢[PRAAx] x3 ≐ y3) (h4 : Γ ⊢[PRAAx] x4 ≐ y4) (h6 : Γ ⊢[PRAAx] x6 ≐ y6)
    (h7 : Γ ⊢[PRAAx] x7 ≐ y7) (h8 : Γ ⊢[PRAAx] x8 ≐ y8) (h9 : Γ ⊢[PRAAx] x9 ≐ y9)
    (h10 : Γ ⊢[PRAAx] x10 ≐ y10) :
    Γ ⊢[PRAAx]
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10) ≐
      (y0 + y1 + y2 + y3 + y4 + x5 + y6 + y7 + y8 + y9 + y10) := by
  ipra_congr
    (var 0 + var 1 + var 2 + var 3 + var 4 + var 5 + var 6 + var 7 + var 8 + var 9 + var 10 : PTm 11)
    with [h0, h1, h2, h3, h4, .eqRefl _, h6, h7, h8, h9, h10]

theorem congr_all_metavars {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) :
    Γ ⊢[PRAAx] (fstT (pairT a b) + c + sndT (pairT a b)) ≐ (a + c + b) := by
  ipra_congr (var 0 + var 1 + var 2 : PTm 3) with [fst_pair _ _, .eqRefl _, snd_pair _ _]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (opaqueF a + opaqueF c) ≐ (opaqueF b + opaqueF c) := by
  ipra_congr (opaqueF (var 0) + opaqueF (var 1) : PTm 2) with [h, .eqRefl _]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (PTm.num 2 * a + PTm.num 3 * c) ≐ (PTm.num 2 * b + PTm.num 3 * c) := by
  ipra_congr (PTm.num 2 * var 0 + PTm.num 3 * var 1) with [h, .eqRefl _]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] wrappedAdd a c ≐ wrappedAdd b c := by
  ipra_congr (wrappedAdd (var 0) (var 1) : PTm 2) with [h, .eqRefl _] using [wrappedAdd]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] manualF a c ≐ manualF b d := by
  ipra_congr (manualF (var 0) (var 1) : PTm 2) with [h1, h2] using [subst_manualF]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) (i : Fin 2)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (a + (![c, d] : Fin 2 → PTm n) i) ≐ (b + (![c, d] : Fin 2 → PTm n) i) := by
  ipra_congr (var 0 + var 1 : PTm 2) with [h, .eqRefl _]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c step : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    let tm := a + c
    Γ ⊢[PRAAx] (tm + step) ≐ (b + c + step) := by
  intro tm
  ipra_congr (var 0 + var 1 + var 2 : PTm 3) with [h, .eqRefl c, .eqRefl step] using [tm]

private example {n : ℕ} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : PTm n) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → PTm n) 5 = x5 ∧
    (![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] : Fin 12 → PTm n) 11 = x11 :=
  ⟨vec6_5 x0 x1 x2 x3 x4 x5, vec12_11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11⟩

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) (bad : Nat)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (a + c) ≐ (b + c) := by
  let _ := bad
  fail_if_success ipra_congr (var 0 + var 1 : PTm 2) with [h]
  fail_if_success ipra_congr (var 0 + var 1 : PTm 2) with [h, .eqRefl c, .eqRefl c]
  fail_if_success ipra_congr (var 0 * var 1 : PTm 2) with [h, .eqRefl c]
  fail_if_success ipra_congr (var 0 + var 1 : PTm 2) with [bad, .eqRefl c]
  ipra_congr (var 0 + var 1 : PTm 2) with [h, .eqRefl c]

/-! ## `ipra_congr_app`: argument order, unchanged arguments and named templates -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] opaqueF a ≐ opaqueF b := by
  ipra_congr_app opaqueF [h]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] manualF a c ≐ manualF b c := by
  fail_if_success ipra_congr_app manualF [h] using [subst_manualF]
  fail_if_success ipra_congr_app manualF [.eqRefl c, h] using [subst_manualF]
  ipra_congr_app manualF [h, .eqRefl _] using [subst_manualF]

private def weighted {n : ℕ} (k : ℕ) (x y : PTm n) := num k * x + y

-- The parameter is fixed. It uses no slot, and changing it must fail.
private example {n : ℕ} {Γ : List (Fm PTm n)} (k : ℕ) (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] weighted k a c ≐ weighted k b c := by
  fail_if_success ipra_congr_app (weighted (k + 1)) [h, .eqRefl c] using [weighted]
  fail_if_success ipra_congr_app (weighted k) [.eqRefl c, h] using [weighted]
  ipra_congr_app (weighted k) [h, .eqRefl c] using [weighted]

-- In the original syntax a single identifier can already name an entire template.
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] (c + a) ≐ (c + b) := by
  let body : PTm 2 := var 1 + var 0
  ipra_congr body with [h, .eqRefl c] using [body]

/-! ## `eqPairOf`, `eqSubstPairs`, `eqSubstPairs_of_eq` -/

theorem substPairs_arity0 {n : ℕ} {Γ : List (Fm PTm n)}
    (raw : Γ ⊢[PRAAx] (zero : PTm n) ≐ zero) :
    Γ ⊢[PRAAx] (zero : PTm n) ≐ zero :=
  eqSubstPairs_of_eq (zero ≐ zero : Fm PTm 0) ![] (by simp) (by simp) raw

theorem substPairs_arity1 {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) (raw : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] b ≐ zero :=
  eqSubstPairs_of_eq (var 0 ≐ zero : Fm PTm 1) ![eqPairOf h] (by simp) (by simp) raw

theorem substPairs_arity10 {n : ℕ} {Γ : List (Fm PTm n)}
    (d A B x q r p t C D q0 r0 p0 t0 C0 D0 : PTm n)
    (hq : Γ ⊢[PRAAx] q0 ≐ q) (hr : Γ ⊢[PRAAx] r0 ≐ r) (hp : Γ ⊢[PRAAx] p0 ≐ p)
    (ht : Γ ⊢[PRAAx] t0 ≐ t) (hC : Γ ⊢[PRAAx] C0 ≐ C) (hD : Γ ⊢[PRAAx] D0 ≐ D)
    (raw : Γ ⊢[PRAAx] pred10 d A B x q0 r0 p0 t0 C0 D0) :
    Γ ⊢[PRAAx] pred10 d A B x q r p t C D :=
  eqSubstPairs_of_eq
    (pred10 (var 6) (var 7) (var 8) (var 9) (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Fm PTm 10)
    ![eqPairOf hq, eqPairOf hr, eqPairOf hp, eqPairOf ht, eqPairOf hC, eqPairOf hD,
      eqPairOf (.eqRefl d), eqPairOf (.eqRefl A), eqPairOf (.eqRefl B), eqPairOf (.eqRefl x)]
    (by simp [subst_pred10, Matrix.cons_val])
    (by simp [subst_pred10, Matrix.cons_val])
    raw

/-! ## `ipra_eqSubsts`: positive and negative checks -/

theorem eqSubsts_arity0 {n : ℕ} {Γ : List (Fm PTm n)}
    (raw : Γ ⊢[PRAAx] (zero : PTm n) ≐ zero) :
    Γ ⊢[PRAAx] (zero : PTm n) ≐ zero := by
  ipra_eqSubsts (zero ≐ zero : Fm PTm 0) with [] from raw using []

theorem eqSubsts_arity1 {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) (raw : Γ ⊢[PRAAx] (PTm.num 2 * a) ≐ c) :
    Γ ⊢[PRAAx] (PTm.num 2 * b) ≐ c := by
  ipra_eqSubsts (PTm.num 2 * var 0 ≐ var 1) with [h, .eqRefl _] from raw

theorem eqSubsts_arity2_fst {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (raw : Γ ⊢[PRAAx] fstT (pairT a b) ≐ c) :
    Γ ⊢[PRAAx] a ≐ c := by
  ipra_eqSubsts (var 0 ≐ var 1 : Fm PTm 2) with [fst_pair _ _, .eqRefl _] from raw

theorem eqSubsts_arity10 {n : ℕ} {Γ : List (Fm PTm n)}
    (d A B x q r p t C D q0 r0 p0 t0 C0 D0 : PTm n)
    (hq : Γ ⊢[PRAAx] q0 ≐ q) (hr : Γ ⊢[PRAAx] r0 ≐ r) (hp : Γ ⊢[PRAAx] p0 ≐ p)
    (ht : Γ ⊢[PRAAx] t0 ≐ t) (hC : Γ ⊢[PRAAx] C0 ≐ C) (hD : Γ ⊢[PRAAx] D0 ≐ D)
    (raw : Γ ⊢[PRAAx] pred10 d A B x q0 r0 p0 t0 C0 D0) :
    Γ ⊢[PRAAx] pred10 d A B x q r p t C D := by
  ipra_eqSubsts
    (pred10 (var 6) (var 7) (var 8) (var 9) (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Fm PTm 10)
    with [hq, hr, hp, ht, hC, hD, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _]
    from raw using [subst_pred10]

theorem eqSubsts_quantified {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b)
    (raw : Γ ⊢[PRAAx] Fm.all (var 0 + Syn.shift a ≐ var 0 + Syn.shift a)) :
    Γ ⊢[PRAAx] Fm.all (var 0 + Syn.shift b ≐ var 0 + Syn.shift b) := by
  ipra_eqSubsts (Fm.all (var 0 + var 1 ≐ var 0 + var 1) : Fm PTm 1)
    with [h] from raw using [Syn.up_zero, Syn.up_succ]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) (f : PTm n → PTm n → (Γ ⊢[PRAAx] pred2 a c)) :
    Γ ⊢[PRAAx] pred2 b c := by
  ipra_eqSubsts (pred2 (var 0) (var 1) : Fm PTm 2) with [h, .eqRefl _] from f a c using [subst_pred2]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) (raw : Γ ⊢[PRAAx] pred2 a c ⋏ pred2 c c) :
    Γ ⊢[PRAAx] pred2 b c := by
  ipra_eqSubsts (pred2 (var 0) (var 1) : Fm PTm 2) with [h, .eqRefl _] from raw.andE₁ using [subst_pred2]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) (raw : Γ ⊢[PRAAx] pred2 a c) :
    Γ ⊢[PRAAx] pred2 b c := by
  let φm : Fm PTm n := pred2 a c
  have raw' : Γ ⊢[PRAAx] φm := raw
  ipra_eqSubsts (pred2 (var 0) (var 1) : Fm PTm 2) with [h, .eqRefl _] from raw' using [φm, subst_pred2]

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) (bad : Nat)
    (h : Γ ⊢[PRAAx] a ≐ b) (raw : Γ ⊢[PRAAx] a ≐ c) :
    Γ ⊢[PRAAx] b ≐ c := by
  let _ := bad
  fail_if_success ipra_eqSubsts (var 0 ≐ var 1 : Fm PTm 2) with [h] from raw
  fail_if_success ipra_eqSubsts (var 0 ≐ var 1 : Fm PTm 2) with [.eqRefl a, .eqRefl c] from raw
  fail_if_success ipra_eqSubsts (var 0 ≐ var 0 : Fm PTm 2) with [h, .eqRefl c] from raw
  fail_if_success ipra_eqSubsts (var 0 ≐ var 1 : Fm PTm 2) with [h, .eqRefl a] from raw
  fail_if_success ipra_eqSubsts (var 0 ≐ var 1 : Fm PTm 2) with [bad, .eqRefl c] from raw
  ipra_eqSubsts (var 0 ≐ var 1 : Fm PTm 2) with [h, .eqRefl c] from raw

end LeanProofs.IPRA.Checks.CongruenceTacticTests
