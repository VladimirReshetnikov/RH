import IPRADerivations.Core.InductTactics

/-!
# Regression suite for `Core/InductTactics`

Standalone positive and negative checks covering:
* `ipra_induct` and `ipra_induct_upto` (auto-abstraction of `PTm n`, `ZT n`, `Fm PTm n`,
  `N`-free `Fm.shift` subformulas, `PTm 2` bodies at `n = 2`, compound targets like `pred M`,
  and `Syn.subst ![a, N] f` vector literals);
* `ipra_sum_congr`, `ipra_sum_zero`, and `ipra_prod_congr`;
* `ipra_cases` (`as [h1, h2]` and shared `as h` with carried hypotheses);
* `ipra_elims` (multi-binder `.all` instantiation with `.imp` premises);
* `ipra_witness` with shifted terms, arbitrary formulas and nested quantifiers,
* negative `fail_if_success` checks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.InductTacticsTests

open_ipra
open LeanProofs.ConciseIPRA

section Helpers

private def stepLaw {n : ℕ} (N a : PTm n) : Fm PTm n := N ≐ N ⋏ a ≐ a

@[simp] private theorem subst_stepLaw {n m : ℕ} (σ : Fin n → PTm m) (N a : PTm n) :
    (stepLaw N a).subst σ = stepLaw (Syn.subst σ N) (Syn.subst σ a) := by
  simp [stepLaw]

private def hiddenQF {n : ℕ} (a : PTm n) : Fm PTm n := a ≐ a

private theorem hiddenQF_QF {n : ℕ} (a : PTm n) : (hiddenQF a).QF := True.intro

@[simp] private theorem subst_hiddenQF {n m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    (hiddenQF a).subst σ = hiddenQF (Syn.subst σ a) := by
  simp [hiddenQF]

end Helpers

/-! ## `ipra_induct` and `ipra_induct_upto` positive checks -/

-- 1. Simple PTm equality (no `using`, auto-QF)
private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] (zero * N ≐ zero) := by
  ipra_induct N
  · exact zero_mul zero
  · ipra_step [_ih]
    exact zero_mul (succ (var 0))

-- 2. Conjunction of `le`, `lt`, and `ZT.eq` (auto-QF + ZT shifting)
private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n) :
    Γ ⊢[PRAAx] (le N N ⋏ lt N (succ N) ⋏ ZT.eq (ZT.ofNat N + ZT.ofNat a) (ZT.ofNat N + ZT.ofNat a)) := by
  ipra_induct N
  · refine .andI (le_refl zero) (.andI (le_refl (succ zero)) ?_)
    exact ZT.derive rfl
  · ipra_step [_ih]
    refine .andI (le_refl _) (.andI (le_refl _) (ZT.derive rfl))

-- 3. `ipra_induct_upto` on custom `def stepLaw` + `ipra_step [ih, hlt]`
private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n) (ha : Γ ⊢[PRAAx] a ≐ a) :
    Γ ⊢[PRAAx] stepLaw N a := by
  ipra_induct_upto N
  · exact .andI (.eqRefl zero) ha
  · ipra_step [_ih, _hlt] with [ha]
    exact .andI (.eqRefl _) ha

-- 4a. Formula with `N`-free `hiddenQF` subformula (shifted via `Fm.shift` so no `hiddenQF_QF` needed)
private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n) (ha : Γ ⊢[PRAAx] hiddenQF a) :
    Γ ⊢[PRAAx] (N + zero ≐ N ⋏ hiddenQF a) := by
  ipra_induct N
  · exact .andI (zero_add zero) ha
  · ipra_step [ih] with [ha]
    exact .andI ((succ_add (var 0) zero).eqTrans (congrSucc ih.andE₁)) ha

-- 4b. Formula at `n = 2` with `PTm 2` body inside `ap2 (sumF body) N x`
private example {Γ : List (Fm PTm 2)} (body : PTm 2) (N x : PTm 2) :
    Γ ⊢[PRAAx] (ap2 (sumF body) N x ≐ ap2 (sumF body) N x) := by
  ipra_induct N
  · exact .eqRefl _
  · ipra_step [_ih]
    exact .eqRefl _

-- 4c. Formula where `hiddenQF` directly contains `N`, passing `.QF` lemma in `using [...]`
private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] hiddenQF N := by
  ipra_induct N using [hiddenQF_QF]
  · exact .eqRefl _
  · ipra_step [_ih] using [subst_hiddenQF]
    exact .eqRefl _

-- 5a. Compound target term `pred M`
private example {n : ℕ} {Γ : List (Fm PTm n)} (M : PTm n) :
    Γ ⊢[PRAAx] (zero * pred M ≐ zero) := by
  ipra_induct (pred M)
  · exact zero_mul zero
  · ipra_step [_ih]
    exact zero_mul (succ (var 0))

-- 5b. Abstracting inside `Syn.subst ![a, N] f`
private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (a N : PTm n) :
    Γ ⊢[PRAAx] (Syn.subst ![a, N] f ≐ Syn.subst ![a, N] f) := by
  ipra_induct N
  · exact .eqRefl _
  · ipra_step [_ih]
    exact .eqRefl _

/-! ## `ipra_sum_congr`, `ipra_sum_zero`, `ipra_prod_congr` checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF f) N x := by
  ipra_sum_congr [hlt] with [hr := (.eqRefl x : Γ ⊢[PRAAx] x ≐ x)]
  exact congrInst2 f (.eqRefl _) hr

private example {n : ℕ} {Γ : List (Fm PTm n)} (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) N x ≐ zero := by
  ipra_sum_zero
  simp [inst2]
  exact .eqRefl _

private example {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ ap2 (prodF f) N x := by
  ipra_prod_congr
  exact .eqRefl _

/-! ## `ipra_cases` checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] a ≐ b := by
  ipra_cases (zero_or_succ a) as [hz, hs] with [h]
  · exact h
  · exact h

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] a ≐ b := by
  ipra_cases (zero_or_succ a) as ha with [h]
  · exact h
  · exact h

/-! ## `ipra_elims` checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (t₁ t₂ a : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (Fm.all (var 0 + var 1 ≐ Syn.shift (Syn.shift a)))) :
    Γ ⊢[PRAAx] (t₂ + t₁ ≐ a) := by
  ipra_elims h at [t₁, t₂]

private example {n : ℕ} {Γ : List (Fm PTm n)} (t₁ t₂ t₃ a : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (Fm.all (Fm.all (
      (var 2 ≐ var 1) ⟶ (var 1 ≐ var 0) ⟶ (var 0 ≐ Syn.shift (Syn.shift (Syn.shift a))) ⟶
      (var 2 ≐ Syn.shift (Syn.shift (Syn.shift a)))))))
    (h12 : Γ ⊢[PRAAx] t₁ ≐ t₂) (h23 : Γ ⊢[PRAAx] t₂ ≐ t₃) (h3a : Γ ⊢[PRAAx] t₃ ≐ a) :
    Γ ⊢[PRAAx] (t₁ ≐ a) := by
  ipra_elims h at [t₁, t₂, t₃] with [h12, h23, h3a]

/-! ## Negative checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n) (ha : Γ ⊢[PRAAx] a ≐ a) :
    Γ ⊢[PRAAx] (a ≐ a) := by
  let _ := N
  fail_if_success ipra_induct N
  exact ha

private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (var 0 ≐ Syn.shift N)) :
    Γ ⊢[PRAAx] Fm.all (var 0 ≐ Syn.shift N) := by
  fail_if_success ipra_induct N
  exact h

private example {n : ℕ} {Γ : List (Fm PTm n)} (a t : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ a) :
    Γ ⊢[PRAAx] a ≐ a := by
  let _ := t
  fail_if_success ipra_elims h at [t]
  exact h

private example {n : ℕ} {Γ : List (Fm PTm n)} (t₁ t₂ : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (var 0 ≐ var 0)) :
    Γ ⊢[PRAAx] t₁ ≐ t₁ := by
  let _ := t₂
  let _ := h
  fail_if_success ipra_elims h at [t₁, t₂]
  exact .eqRefl t₁

/-! ## `ipra_sum_le`, Pattern A `ipra_elims`, and `refine .andI` checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (x y N extra : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))))
    (heq : Γ ⊢[PRAAx] extra ≐ extra) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (ap2 (sumF g) N y) := by
  ipra_sum_le [hi] with [h, heq]
  have _ := heq
  ipra_elims h at [var 0] with [hi]

private example {n : ℕ} {Γ : List (Fm PTm n)} (N a b : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (Fm.all (le (var 1) (var 0) ⟶
      (inst2 (var 0 + zero : PTm 2) (var 1) (Syn.shift (Syn.shift b)) ≐ var 1))))
    (hle : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 (var 0 + zero : PTm 2) (Syn.shift a) (Syn.shift b) ≐ Syn.shift a)) := by
  ipra_enter [hi] with [h, hle]
  ipra_elims h at [Syn.shift a, Syn.shift N] with [hle] using [Syn.shift]

private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] (zero * N ≐ zero) ⋏ (N + zero ≐ N) := by
  refine .andI ?_ ?_
  · ipra_induct N
    · exact mul_zero _
    · exact (mul_succ _ _).eqTrans ((congrAdd Prf.hyp0 (.eqRefl zero)).eqTrans (add_zero zero))
  · exact add_zero N

/-! ## `ipra_witness` checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (t : PTm n) :
    Γ ⊢[PRAAx] Fm.ex (var 0 ≐ Syn.shift t) := by
  fail_if_success ipra_witness (var 0 : PTm (n + 1))
  ipra_witness t
  fail_if_success ipra_witness t
  exact .eqRefl t

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.ex (stepLaw (var 0) (Syn.subst (fun i => var i.succ) a)) := by
  ipra_witness (a + b) using [subst_stepLaw]
  exact .andI (.eqRefl _) (.eqRefl _)

private example {n : ℕ} {Γ : List (Fm PTm n)} (φ : Fm PTm n) (h : Γ ⊢[PRAAx] φ) :
    Γ ⊢[PRAAx] Fm.ex (Fm.shift φ) := by
  ipra_witness zero
  exact h

-- An opaque body may have no substitution redex. In that case the
-- instantiated formula itself is the goal.
private example {n : ℕ} {Γ : List (Fm PTm n)} (w : PTm n) (φ : Fm PTm (n + 1))
    (h : Γ ⊢[PRAAx] φ.subst (Syn.inst w)) : Γ ⊢[PRAAx] Fm.ex φ := by
  ipra_witness w
  fail_if_success ipra_ind_simp
  exact h

private example {n : ℕ} {Γ : List (Fm PTm n)} (w : PTm n) :
    Γ ⊢[PRAAx] Fm.ex (Fm.ex (var 1 ≐ var 0)) := by
  ipra_witness w
  ipra_witness w
  exact .eqRefl w

-- Lift the witness under the universal binder without capturing the fresh variable.
private example {n : ℕ} {Γ : List (Fm PTm n)} (w : PTm n) :
    Γ ⊢[PRAAx] Fm.ex (Fm.all (var 1 ≐ Syn.shift (Syn.shift w))) := by
  ipra_witness w
  exact .allI (.eqRefl (Syn.shift w))

/-! ## `ipra_obtain` checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (h2 : Γ ⊢[PRAAx] (a ≐ b) ⋏ (c ≐ d)) :
    Γ ⊢[PRAAx] (c ≐ d) ⋏ (a ≐ b) := by
  ipra_obtain ⟨hab, hcd⟩ := h2
  exact .andI hcd hab

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d e f : PTm n)
    (h3 : Γ ⊢[PRAAx] (a ≐ b) ⋏ ((c ≐ d) ⋏ (e ≐ f)))
    (hL3 : Γ ⊢[PRAAx] ((a ≐ b) ⋏ (c ≐ d)) ⋏ (e ≐ f)) :
    Γ ⊢[PRAAx] (e ≐ f) ⋏ (c ≐ d) ⋏ (a ≐ b) := by
  ipra_obtain ⟨ha, hb, hc⟩ := h3
  ipra_obtain ⟨⟨_, hb2⟩, _⟩ := hL3
  exact .andI hc (.andI hb2 ha)

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (h1 : Γ ⊢[PRAAx] a ≐ b) (h2 : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] c ≐ d := by
  ipra_obtain ⟨_, res⟩ := Prf.andI h1 h2
  exact res

private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n)
    (hs : Γ ⊢[PRAAx] stepLaw N a) :
    Γ ⊢[PRAAx] a ≐ a := by
  ipra_obtain ⟨_, ha⟩ := hs
  exact ha

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (hc : Γ ⊢[PRAAx] c ≐ c)
    (hex : Γ ⊢[PRAAx] Fm.ex (Fm.shift (a ≐ b))) :
    Γ ⊢[PRAAx] (a ≐ b) ⋏ (c ≐ c) := by
  ipra_obtain ⟨hb⟩ := hex with [hc]
  exact .andI hb hc

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (hc : Γ ⊢[PRAAx] c ≐ c)
    (hex : Γ ⊢[PRAAx] Fm.ex ((var 0 ≐ Syn.shift a) ⋏ lt (var 0) (Syn.shift b))) :
    Γ ⊢[PRAAx] lt a b ⋏ (c ≐ c) := by
  ipra_obtain ⟨h1, h2⟩ := hex with [hc]
  exact .andI (lt_congr h1 (.eqRefl _) h2) hc

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (bad : Nat)
    (hEq : Γ ⊢[PRAAx] a ≐ b)
    (hPair : Γ ⊢[PRAAx] (a ≐ b) ⋏ (b ≐ a)) :
    Γ ⊢[PRAAx] (a ≐ b) ⋏ (b ≐ a) := by
  let _ := bad
  let _ := hEq
  fail_if_success ipra_obtain x := bad
  fail_if_success ipra_obtain ⟨h1, h2⟩ := hEq
  fail_if_success ipra_obtain ⟨h1, h2, h3⟩ := hPair
  fail_if_success ipra_obtain ⟨h1, h2⟩ := hPair with [hEq]
  exact hPair

/- The operation depends on the arity, but its supplying instance does
not. Rebuilding the application must preserve the section instance. -/
private class UniformOperation where
  op {n : ℕ} : PTm n → PTm n
  subst_op {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (op x) = op (Syn.subst σ x)

open UniformOperation

private example [UniformOperation] {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] op N ≐ op N := by
  ipra_induct N using [subst_op]
  · exact .eqRefl _
  · exact .eqRefl _

private example [UniformOperation] {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] op N ≐ op N := by
  ipra_induct_upto N using [subst_op]
  · exact .eqRefl _
  · exact .eqRefl _

end LeanProofs.IPRA.Checks.InductTacticsTests
