import IPRADerivations.Core.SumTactics

/-!
# Regression suite for `Core/SumTactics`

Standalone positive and negative regression checks covering all six tactic families in
`Core/SumTactics`:

* `ipra_sum_lin`: 1-sum equality auto-close, 1-sum weighted inequality, multi-sum with inline
  `w * d` and `abbrev` invariant (`VitaliEstimate`), telescoping + linear-`N` upper/lower bounds
  (`TaggedFTC`), quadratic `N * succ N` (`BernsteinContraction.ramp_bound`), left/right block
  strides `N * R` / `R * N` (`GridIntegral`), `sum2F` 2-parameter sums, explicit `on N`, and
  negative `fail_if_success` checks;
* `ipra_sum_unfold` & `ipra_sum_unfold!`: `sumF`/`prodF`/`sum2F`/`prod2F` redexes, `at h`,
  `abbrev` wrapper preservation, user `abbrev` body folding control, nested `succ (succ N)`
  discharge via `ipra_alg`/`ipra_le!`, and negative checks;
* `ipra_sum_split`, `ipra_prod_split`, `ipra_sum_cut`: additive, witness, inequality, and algebraic
  cut splitting (`succ K * (M + M)`), `at h`, and suffix dropping;
* `ipra_sum_shift`: `succ M`, `abbrev` wrapper, `with hEq`, `at h`, `using`;
* `ipra_term_le` & `ipra_sum_elim`: auto index, `at i`, additive slack, `with`, `as r`, direct
  close, `using`;
* `ipra_prod_le`, `ipra_prod_const`, `ipra_sum_const`, `ipra_prod_pos`, `ipra_prod_one`,
  `ipra_fubini` (forward, backward, `at h`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.SumTacticsTests

open_ipra
open LeanProofs.ConciseIPRA

section Fixtures

/-- User body abbreviation to check that `inst2` does not unfold unless explicitly requested. -/
private abbrev tagBody (f : PTm 2) : PTm 2 := f + (one : PTm 2)

private theorem inst2_tagBody {n : ℕ} (f : PTm 2) (i x : PTm n) :
    inst2 (tagBody f) i x = inst2 f i x + one := by
  simp [inst2, tagBody]

/-- Wrapper abbreviation around `ap2 (prodF _)`. -/
private abbrev upperWrap {n : ℕ} (b : PTm 2) (N z : PTm n) : PTm n := ap2 (prodF b) N z

/-- Wrapper abbreviation mimicking `FibonacciDiagonal.diag`. -/
private abbrev diagWrap {n : ℕ} (b : PTm 2) (m : PTm n) : PTm n := ap2 (sumF b) (succ m) m

/-- Multi-sum invariant mimicking `VitaliEstimate.VInv`. -/
private abbrev vInv {n : ℕ} (w d a b e₁ e₂ e₃ : PTm 2) (η K J x : PTm n) : Fm PTm n :=
  le (ap2 (sumF (w * d)) J x)
    (η * ap2 (sumF w) J x + two * K * ap2 (sumF (w * e₁)) J x +
      ap2 (sumF (w * (a * e₂))) J x + ap2 (sumF (w * (b * e₃))) J x)

/-- Upper telescoping invariant mimicking `TaggedFTC.UInv`. -/
private abbrev uInv {n : ℕ} (G Hp Hm Δ : PTm 2) (ek ep J x : PTm n) : Fm PTm n :=
  le (inst2 G J x + ap2 (sumF Hm) J x)
    (inst2 G zero x + ap2 (sumF Hp) J x + ap2 (sumF Δ) J x * ek +
      (num 4 * J + ap2 (sumF Δ) J x) * ep)

/-- Lower telescoping invariant mimicking `TaggedFTC.LInv`. -/
private abbrev lInv {n : ℕ} (G Hp Hm Δ : PTm 2) (ek ep J x : PTm n) : Fm PTm n :=
  le (inst2 G zero x + ap2 (sumF Hp) J x)
    (inst2 G J x + ap2 (sumF Hm) J x + ap2 (sumF Δ) J x * ek +
      (num 4 * J + ap2 (sumF Δ) J x) * ep)

end Fixtures

/-! ## 1. `ipra_sum_lin` tests -/

-- 1a. 1-sum equality auto-close (`sum_add`)
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody f g)) M x ≐ ap2 (sumF f) M x + ap2 (sumF g) M x := by
  ipra_sum_lin

-- 1b. 1-sum weighted inequality (`BernsteinContraction.weighted_bound` pattern)
private example {n : ℕ} {Γ : List (Fm PTm n)} {h w : PTm 2} {N x K : PTm n}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 h (var 0) (Syn.shift x)) (Syn.shift K * inst2 w (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF h) N x) (K * ap2 (sumF w) N x) := by
  ipra_sum_lin [hlt] with [hp]
  ipra_elims hp at [var 0] with [hlt]

-- 1c. 5-sum with inline `w * d` & `abbrev vInv` (`VitaliEstimate` pattern)
private example {n : ℕ} {Γ : List (Fm PTm n)} (w d a b e₁ e₂ e₃ : PTm 2) {η K N x : PTm n}
    (hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 w (var 0) (Syn.shift x) * inst2 d (var 0) (Syn.shift x))
        (Syn.shift η * inst2 w (var 0) (Syn.shift x) +
          two * Syn.shift K * (inst2 w (var 0) (Syn.shift x) * inst2 e₁ (var 0) (Syn.shift x)) +
          inst2 w (var 0) (Syn.shift x) * (inst2 a (var 0) (Syn.shift x) * inst2 e₂ (var 0) (Syn.shift x)) +
          inst2 w (var 0) (Syn.shift x) * (inst2 b (var 0) (Syn.shift x) * inst2 e₃ (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] vInv w d a b e₁ e₂ e₃ η K N x := by
  ipra_sum_lin [hlt] with [hpt]
  ipra_elims hpt at [var 0] with [hlt]

-- 1d. Telescoping + linear-`N` upper (`TaggedFTC.tagged_upper` pattern)
private example {n : ℕ} {Γ : List (Fm PTm n)} (G Hp Hm Δ : PTm 2) {ek ep N x : PTm n}
    (hc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 G (succ (var 0)) (Syn.shift x) + inst2 Hm (var 0) (Syn.shift x))
        (inst2 G (var 0) (Syn.shift x) + inst2 Hp (var 0) (Syn.shift x) +
          inst2 Δ (var 0) (Syn.shift x) * Syn.shift ek +
          (num 4 + inst2 Δ (var 0) (Syn.shift x)) * Syn.shift ep))) :
    Γ ⊢[PRAAx] uInv G Hp Hm Δ ek ep N x := by
  ipra_sum_lin [hlt]
  have h1 := hc.allOpen.wk.impE hlt
  ipra_le! with [h1] using [Syn.shift]

-- 1e. Telescoping + linear-`N` lower (`TaggedFTC.tagged_lower` pattern)
private example {n : ℕ} {Γ : List (Fm PTm n)} (G Hp Hm Δ : PTm 2) {ek ep N x : PTm n}
    (hc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 G (var 0) (Syn.shift x) + inst2 Hp (var 0) (Syn.shift x))
        (inst2 G (succ (var 0)) (Syn.shift x) + inst2 Hm (var 0) (Syn.shift x) +
          inst2 Δ (var 0) (Syn.shift x) * Syn.shift ek +
          (num 4 + inst2 Δ (var 0) (Syn.shift x)) * Syn.shift ep))) :
    Γ ⊢[PRAAx] lInv G Hp Hm Δ ek ep N x := by
  ipra_sum_lin [hlt]
  have h1 := hc.allOpen.wk.impE hlt
  ipra_le! with [h1] using [Syn.shift]

-- 1f. Quadratic `N * succ N` (`BernsteinContraction.ramp_bound` pattern)
private example {n : ℕ} {Γ : List (Fm PTm n)} {h : PTm 2} {N x K : PTm n}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 h (var 0) (Syn.shift x)) (Syn.shift K * succ (var 0)))) :
    Γ ⊢[PRAAx] le (two * ap2 (sumF h) N x) (K * (N * succ N)) := by
  ipra_sum_lin [hlt]
  have h1 := hp.allOpen.wk.impE hlt
  ipra_le! with [h1] using [Syn.shift]

-- 1g. Left block stride `N * R` (`GridIntegral` pattern)
private example {n : ℕ} {Γ : List (Fm PTm n)} {F C : PTm 2} {x N R e : PTm n}
    (hc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (ap2 (sumF (offB F)) (Syn.shift R) (pairT (var 0 * Syn.shift R) (Syn.shift x)))
        (Syn.shift R * (inst2 C (var 0) (Syn.shift x) + Syn.shift e)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF F) (N * R) x) (R * ap2 (sumF C) N x + N * R * e) := by
  ipra_sum_lin [hc_at]
  have h1 := hc.allOpen.wk.impE hc_at
  ipra_le! with [h1] using [Syn.shift]

-- 1h. Right block stride `R * N`
private example {n : ℕ} {Γ : List (Fm PTm n)} {F C : PTm 2} {x N R : PTm n}
    (hc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (ap2 (sumF (offB F)) (Syn.shift R) (pairT (Syn.shift R * var 0) (Syn.shift x)) ≐
        Syn.shift R * inst2 C (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ap2 (sumF F) (R * N) x ≐ R * ap2 (sumF C) N x := by
  ipra_sum_lin [hi] with [hc]
  ipra_elims hc at [var 0] with [hi]

-- 1i. `sum2F` 2-parameter sum
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 3) (N p q : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst3 f (var 0) (Syn.shift p) (Syn.shift q)) (inst3 g (var 0) (Syn.shift p) (Syn.shift q)))) :
    Γ ⊢[PRAAx] le (ap3 (sum2F f) N p q) (ap3 (sum2F g) N p q) := by
  ipra_sum_lin [hi] with [h]
  ipra_elims h at [var 0] with [hi]

-- 1j. Explicit `on N` when goal has multiple distinct bounds (closes automatically!)
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (N M x y : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (ap2 (sumF f) N x + ap2 (sumF g) M y) := by
  ipra_sum_lin on N

-- The optional keyword stays local to the tactic, even when the bound is named `on`.
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (on M x y : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) on x) (ap2 (sumF f) on x + ap2 (sumF g) M y) := by
  ipra_sum_lin on on

-- Rewriting a shifted parameter must preserve the old sum in the IH.
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody f g)) N (pairT x y) ≐
      ap2 (sumF f) N (pairT x y) + ap2 (sumF g) N (pairT x y) := by
  ipra_sum_lin on N using [shift_pairT]

private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 3) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst3 f (var 0) (pairT (Syn.shift x) (Syn.shift y)) (Syn.shift z))
        (inst3 g (var 0) (pairT (Syn.shift x) (Syn.shift y)) (Syn.shift z)))) :
    Γ ⊢[PRAAx] le (ap3 (sum2F f) N (pairT x y) z) (ap3 (sum2F g) N (pairT x y) z) := by
  ipra_sum_lin on N [hi] using [shift_pairT]
  exact h.allOpen.wk.impE hi

-- Both block strides must also expose the normalized offset sum to the pointwise proof.
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (N R x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ap2 (sumF (offB f)) (Syn.shift R) (pairT (var 0 * Syn.shift R) (pairT (Syn.shift x) (Syn.shift y))) ≐
      ap2 (sumF (offB g)) (Syn.shift R) (pairT (Syn.shift R * var 0) (pairT (Syn.shift x) (Syn.shift y))))) :
    Γ ⊢[PRAAx] ap2 (sumF f) (N * R) (pairT x y) ≐ ap2 (sumF g) (R * N) (pairT x y) := by
  ipra_sum_lin on N [hi] using [shift_pairT]
  exact h.allOpen.wk.impE hi

-- 1k. Negative `ipra_sum_lin` checks
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (N M K x y : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (ap2 (sumF f) N x) := by
  let _ := (g, M, K, y)
  fail_if_success (
    have _ : Γ ⊢[PRAAx] le (succ zero + ap2 (sumF f) N x) (ap2 (sumF f) N x) := by
      ipra_sum_lin)
  fail_if_success (
    have _ : Γ ⊢[PRAAx] le (ap2 (sumF f) M x) (ap2 (sumF g) K y) := by
      ipra_sum_lin)
  exact le_refl _

/-! ## 2. `ipra_sum_unfold` and `ipra_sum_unfold!` tests -/

-- 2a. `sumF`: zero, one, two, zero*R, R*zero
private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (R x : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF f) zero x ≐ zero) ⋏
      (ap2 (sumF f) one x ≐ inst2 f zero x) ⋏
      (ap2 (sumF f) two x ≐ inst2 f zero x + inst2 f one x) ⋏
      (ap2 (sumF f) (zero * R) x ≐ zero) ⋏
      (ap2 (sumF f) (R * zero) x ≐ zero) := by
  ipra_sum_unfold

-- 2b. `sumF` body rules: zero body, one body, `var 1` body, `addBody` (non-succ)
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF (zero : PTm 2)) N x ≐ zero) ⋏
      (ap2 (sumF (one : PTm 2)) N x ≐ N) ⋏
      (ap2 (sumF (var 1 : PTm 2)) N x ≐ N * x) ⋏
      (ap2 (sumF (addBody f g)) N x ≐ ap2 (sumF f) N x + ap2 (sumF g) N x) := by
  ipra_sum_unfold

-- 2c. Priority: `succ N` beats `addBody`, plus `prodF`/`sum2F`/`prod2F`
private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (h₂ : PTm 3) (N x p q : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF (addBody f g)) (succ N) x ≐
        ap2 (sumF (addBody f g)) N x + (inst2 f N x + inst2 g N x)) ⋏
      (ap2 (prodF f) two x ≐ inst2 f zero x * inst2 f one x) ⋏
      (ap2 (prodF (one : PTm 2)) N x ≐ one) ⋏
      (ap3 (sum2F h₂) (succ N) p q ≐ ap3 (sum2F h₂) N p q + inst3 h₂ N p q) ⋏
      (ap3 (prod2F h₂) zero p q ≐ one) := by
  ipra_sum_unfold

-- 2d. `at h` + `abbrev` wrapper (`upperWrap`) + preserving user `abbrev` body (`tagBody`)
private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (N z : PTm n)
    (h : Γ ⊢[PRAAx] upperWrap (tagBody f) (succ N) z ≐
      upperWrap (tagBody f) N z * inst2 (tagBody f) N z) :
    Γ ⊢[PRAAx] upperWrap (tagBody f) N z * inst2 (tagBody f) N z ≐
      upperWrap (tagBody f) N z * inst2 (tagBody f) N z := by
  ipra_sum_unfold at h
  exact h.eqSymm.eqTrans h

-- 2e. Unfolding user `abbrev` body explicitly via `using`
private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (tagBody f)) (succ N) x ≐
      ap2 (sumF (tagBody f)) N x + (inst2 f N x + one) := by
  ipra_sum_unfold using [inst2_tagBody]

-- 2f. `ipra_sum_unfold!` on `≐`, `le`, and nested `succ (succ N)`
private example {n : ℕ} {Γ : List (Fm PTm n)} (w f : PTm 2) (N x : PTm n)
    (h0 : Γ ⊢[PRAAx] inst2 f zero x ≐ two)
    (hN : Γ ⊢[PRAAx] le (num 3) (inst2 f N x)) :
    Γ ⊢[PRAAx] (ap2 (sumF (w * f)) one x ≐ inst2 w zero x * two) ⋏
      le (num 3) (ap2 (sumF f) (succ (succ N)) x) := by
  refine .andI ?_ ?_
  · ipra_sum_unfold! with [*, h0]
  · ipra_sum_unfold! with [hN]

-- 2g. Negative check for `ipra_sum_unfold`
private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF f) N x := by
  fail_if_success ipra_sum_unfold
  exact .eqRefl _

/-! ## 3. `ipra_sum_split`, `ipra_prod_split`, and `ipra_sum_cut` tests -/

-- 3a. `ipra_sum_split` direct `M + K`, `with hEq`, `with hLe`, algebraic `M K`, `at h`
private example {n : ℕ} {Γ : List (Fm PTm n)} (g : PTm 2) (M K N x : PTm n)
    (hEq : Γ ⊢[PRAAx] N ≐ M + K) (hLe : Γ ⊢[PRAAx] le M N)
    (hHyp : Γ ⊢[PRAAx] ap2 (sumF g) (M + K) x ≐
      ap2 (sumF g) M x + ap2 (sumF (offB g)) K (pairT M x)) :
    Γ ⊢[PRAAx] (ap2 (sumF g) (M + K) x ≐ ap2 (sumF g) M x + ap2 (sumF (offB g)) K (pairT M x)) ⋏
      (ap2 (sumF g) N x ≐ ap2 (sumF g) M x + ap2 (sumF (offB g)) K (pairT M x)) ⋏
      (ap2 (sumF g) N x ≐ ap2 (sumF g) M x + ap2 (sumF (offB g)) (monus N M) (pairT M x)) ⋏
      (ap2 (sumF g) (succ K * (M + M)) x ≐
        ap2 (sumF g) (K * (M + M)) x + ap2 (sumF (offB g)) (M + M) (pairT (K * (M + M)) x)) := by
  ipra_sum_split at hHyp
  have _ : Γ ⊢[PRAAx] ap2 (sumF g) M x + ap2 (sumF (offB g)) K (pairT M x) ≐
      ap2 (sumF g) M x + ap2 (sumF (offB g)) K (pairT M x) := hHyp
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_sum_split
  · ipra_sum_split with hEq
  · ipra_sum_split with hLe
  · ipra_sum_split (K * (M + M)) (M + M)

-- 3b. `ipra_prod_split`
private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (M K N x : PTm n)
    (hEq : Γ ⊢[PRAAx] N ≐ M + K) (hLe : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] (ap2 (prodF f) (M + K) x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) K (pairT M x)) ⋏
      (ap2 (prodF f) N x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) K (pairT M x)) ⋏
      (ap2 (prodF f) N x ≐ ap2 (prodF f) M x * ap2 (prodF (offB f)) (monus N M) (pairT M x)) ⋏
      (ap2 (prodF f) (succ K * M) x ≐
        ap2 (prodF f) (K * M) x * ap2 (prodF (offB f)) M (pairT (K * M) x)) := by
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_prod_split
  · ipra_prod_split with hEq
  · ipra_prod_split with hLe
  · ipra_prod_split (K * M) M

-- 3c. `ipra_sum_cut`: direct `M + K`, context `le`, explicit `from hMN`
private example {n : ℕ} {Γ : List (Fm PTm n)} (g : PTm 2) (M K N x : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hz : Γ ⊢[PRAAx] Fm.all (inst2 g (Syn.shift M + var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] (ap2 (sumF g) (M + K) x ≐ ap2 (sumF g) M x) ⋏
      (ap2 (sumF g) N x ≐ ap2 (sumF g) M x) ⋏
      (ap2 (sumF g) N x ≐ ap2 (sumF g) M x) := by
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_sum_cut
    exact hz.allOpen
  · ipra_sum_cut [hlt] with [hz]
    let _ := hlt
    ipra_elims hz at [var 0]
  · ipra_sum_cut from hMN [hlt] with [hz]
    let _ := hlt
    ipra_elims hz at [var 0]

/-! ## 4. `ipra_sum_shift` tests -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (M N x : PTm n)
    (hEq : Γ ⊢[PRAAx] N ≐ succ M)
    (hHyp : Γ ⊢[PRAAx] ap2 (sumF f) (succ M) x ≐ inst2 f zero x + ap2 (sumF (shiftBody f)) M x) :
    Γ ⊢[PRAAx] (ap2 (sumF f) (succ M) x ≐ inst2 f zero x + ap2 (sumF (shiftBody f)) M x) ⋏
      (diagWrap f M ≐ inst2 f zero M + ap2 (sumF (shiftBody f)) M M) ⋏
      (ap2 (sumF f) N x ≐ inst2 f zero x + ap2 (sumF (shiftBody f)) M x) ⋏
      (ap2 (sumF (tagBody f)) (succ M) x ≐ (inst2 f zero x + one) + ap2 (sumF (shiftBody (tagBody f))) M x) := by
  ipra_sum_shift at hHyp
  have _ : Γ ⊢[PRAAx] inst2 f zero x + ap2 (sumF (shiftBody f)) M x ≐
      inst2 f zero x + ap2 (sumF (shiftBody f)) M x := hHyp
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_sum_shift
  · ipra_sum_shift
  · ipra_sum_shift with hEq
  · ipra_sum_shift using [inst2_tagBody]

/-! ## 5. `ipra_term_le` and `ipra_sum_elim` tests -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (i M c x : PTm n)
    (hlt : Γ ⊢[PRAAx] lt i M) (hS : Γ ⊢[PRAAx] ap2 (sumF f) M x ≐ zero)
    (hTag : Γ ⊢[PRAAx] ap2 (sumF (tagBody f)) M x ≐ zero) :
    Γ ⊢[PRAAx] le (inst2 f i x) (ap2 (sumF f) M x) ⋏
      le (inst2 f i x) (ap2 (sumF f) M x + c) ⋏
      (inst2 f i x ≐ zero) ⋏
      (inst2 f i x + one ≐ zero) := by
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · ipra_term_le
  · ipra_term_le at i with [hlt]
  · ipra_sum_elim hS at i with [hlt] as r
    exact r
  · fail_if_success ipra_sum_elim hS at M with [hlt]
    ipra_sum_elim hTag at i using [inst2_tagBody]

private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (i M x : PTm n)
    (hlt : Γ ⊢[PRAAx] lt i M) (hS : Γ ⊢[PRAAx] ap2 (sumF f) M x ≐ zero) :
    Γ ⊢[PRAAx] inst2 f i x ≐ zero := by
  let _ := hlt
  ipra_sum_elim hS at i

/-! ## 6. Product tactics & `ipra_fubini` tests -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (a : PTm 3) (N M x y C : PTm n)
    (hle : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))))
    (hconst : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ Syn.shift C)))
    (hsconst : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 g (var 0) (Syn.shift y) ≐ Syn.shift C)))
    (hge1 : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le one (inst2 f (var 0) (Syn.shift x))))
    (hpos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 g (var 0) (Syn.shift y) ≐ succ (pred (inst2 g (var 0) (Syn.shift y))))))
    (hone : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ one)))
    (hFub : Γ ⊢[PRAAx] ap2 (sumF (oB a)) M (pairT N x) ≐ ap2 (sumF (pB a)) N (pairT M x)) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (ap2 (prodF g) N y) ⋏
      (ap2 (prodF f) N x ≐ pw C N) ⋏
      (ap2 (sumF g) N y ≐ N * C) ⋏
      le one (ap2 (prodF f) N x) ⋏
      lt zero (ap2 (prodF f) N x) ⋏
      (ap2 (prodF g) N y ≐ succ (pred (ap2 (prodF g) N y))) ⋏
      (ap2 (prodF f) N x ≐ one) ⋏
      (ap2 (sumF (oB a)) M (pairT N x) ≐ ap2 (sumF (pB a)) N (pairT M x)) ⋏
      (ap2 (sumF (pB a)) N (pairT M x) ≐ ap2 (sumF (oB a)) M (pairT N x)) := by
  ipra_fubini at hFub
  have _ : Γ ⊢[PRAAx] ap2 (sumF (pB a)) N (pairT M x) ≐ ap2 (sumF (pB a)) N (pairT M x) := hFub
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_)))))))
  · ipra_prod_le [hi] with [hle]
    ipra_elims hle at [var 0] with [hi]
  · ipra_prod_const [hi] with [hconst]
    ipra_elims hconst at [var 0] with [hi]
  · ipra_sum_const [hi] with [hsconst]
    ipra_elims hsconst at [var 0] with [hi]
  · ipra_prod_pos [hi] with [hge1]
    ipra_elims hge1 at [var 0] with [hi]
  · ipra_prod_pos [hi] with [hge1]
    ipra_elims hge1 at [var 0] with [hi]
  · ipra_prod_pos [hi] with [hpos]
    ipra_elims hpos at [var 0] with [hi]
  · ipra_prod_one [hi] with [hone]
    ipra_elims hone at [var 0] with [hi]
  · ipra_fubini
  · ipra_fubini

end LeanProofs.IPRA.Checks.SumTacticsTests
