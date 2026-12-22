import IPRADerivations.Core.BinderTactics

/-!
# Regression suite for `Core/BinderTactics`

Standalone positive and negative regression checks covering `ipra_enter`
(stopping semantics, carry validation, duplicate-name rejection, interleaved
spines), `ipra_elim`, `ipra_qfind_upto` and `ipra_qfind_at` (including the
`(by trivial)` quantifier-free default), `ipra_step`, `ipra_branch`, and
`ipra_eqSubst`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.BinderTacticsTests

open_ipra

section Helpers

private def wrappedPred {n : ℕ} (a b : PTm n) : Fm PTm n := a ≐ b

@[simp] private theorem subst_wrappedPred {n m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    (wrappedPred a b).subst σ = wrappedPred (Syn.subst σ a) (Syn.subst σ b) := by
  simp [wrappedPred]

private def eqZero {n : ℕ} (x : PTm n) : Fm PTm n := x ≐ zero

@[simp] private theorem subst_eqZero {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    (eqZero x).subst σ = eqZero (Syn.subst σ x) := by
  simp [eqZero]

private def stepLaw {n : ℕ} (N a : PTm n) : Fm PTm n := N ≐ N ⋏ a ≐ a

@[simp] private theorem subst_stepLaw {n m : ℕ} (σ : Fin n → PTm m) (N a : PTm n) :
    (stepLaw N a).subst σ = stepLaw (Syn.subst σ N) (Syn.subst σ a) := by
  simp [stepLaw]

end Helpers

/-! ## `ipra_enter` positive checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) (h : Γ ⊢[PRAAx] a ≐ a) :
    Γ ⊢[PRAAx] Fm.all (Syn.shift a ≐ Syn.shift a ⋏ var 0 ≐ var 0) := by
  ipra_enter with [h]
  exact .andI h (.eqRefl _)

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] Fm.all ((Syn.shift b ≐ var 0) ⟶ (Syn.shift a ≐ var 0)) := by
  ipra_enter [hp] with [h' := h]
  exact h'.eqTrans hp

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) :
    Γ ⊢[PRAAx] (a ≐ zero ⟶ zero ≐ a) := by
  ipra_enter [hp] with []
  exact hp.eqSymm

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) :
    Γ ⊢[PRAAx] Fm.all ((var 0 ≐ Syn.shift a) ⟶ Fm.all (var 0 ≐ var 0)) := by
  ipra_enter [_hp]
  exact .allI (.eqRefl _)

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) (h : Γ ⊢[PRAAx] a ≐ a) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (Fm.all (Fm.all (
      (var 0 ≐ var 1) ⟶ (var 1 ≐ var 2) ⟶ (var 2 ≐ var 3) ⟶
      (var 3 ≐ Syn.shift (Syn.shift (Syn.shift (Syn.shift a)))) ⟶
      (var 0 ≐ var 0) ⟶ (var 1 ≐ var 1) ⟶ (var 2 ≐ var 2) ⟶
      (var 3 ≐ var 3) ⟶ (var 0 ≐ var 0) ⟶
      Syn.shift (Syn.shift (Syn.shift (Syn.shift a))) ≐ var 0)))) := by
  ipra_enter [h1, h2, h3, h4, _h5, _h6, _h7, _h8, _h9] with [h]
  exact (((h.eqTrans h4.eqSymm).eqTrans h3.eqSymm).eqTrans h2.eqSymm).eqTrans h1.eqSymm

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] Fm.all ((wrappedPred (Syn.shift b) (var 0)) ⟶ (wrappedPred (Syn.shift a) (var 0))) := by
  ipra_enter [hp] with [h] using [wrappedPred]
  exact h.eqTrans hp

-- A nested binder shifts a context named by a local let. The outer
-- premise still has the expanded context when carried into this proof.
private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) :
    Γ ⊢[PRAAx] Fm.all ((var 0 ≐ Syn.shift a) ⟶
      Fm.all ((var 0 ≐ var 1) ⟶ var 0 ≐ Syn.shift (Syn.shift a))) := by
  ipra_enter [hi]
  let Δ := (var 0 ≐ Syn.shift a) :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] _
  ipra_enter [hj] with [hi' := hi]
  exact hj.eqTrans hi'

-- Conversely, only the carried hypothesis names the context.
private example {n : ℕ} {Γ : List (Fm PTm n)} {p : Fm PTm (n + 1)}
    (h : Γ.map Fm.shift ⊢[PRAAx] p) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (Fm.shift p) := by
  let Δ := Γ.map Fm.shift
  have hΔ : Δ ⊢[PRAAx] p := h
  ipra_enter with [hΔ]
  exact hΔ

/-! ## `ipra_enter` negative checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) (bad : Nat) :
    Γ ⊢[PRAAx] (a ≐ zero ⟶ a ≐ zero) := by
  let _ := bad
  fail_if_success ipra_enter [_hp] with [bad]
  exact .impI Prf.hyp0

private example {n : ℕ} {Γ : List (Fm PTm n)} (p q : Fm PTm n)
    (hwrongCtx : (p :: Γ) ⊢[PRAAx] q) :
    Γ ⊢[PRAAx] (p ⟶ q ⟶ q) := by
  let _ := hwrongCtx
  fail_if_success ipra_enter [_hp] with [hwrongCtx]
  exact .impI (.impI Prf.hyp0)

private example {n : ℕ} {Γ : List (Fm PTm n)} (hwrongArity : ([] : List (Fm PTm (n + 1))) ⊢[PRAAx] var 0 ≐ var 0)
    (p : Fm PTm n) :
    Γ ⊢[PRAAx] (p ⟶ p) := by
  let _ := hwrongArity
  fail_if_success ipra_enter [_hp] with [hwrongArity]
  exact .impI Prf.hyp0

private example {n : ℕ} {Γ : List (Fm PTm n)} (p q : Fm PTm n) :
    Γ ⊢[PRAAx] (p ⟶ q ⟶ q) := by
  fail_if_success ipra_enter [h, h]
  exact .impI (.impI Prf.hyp0)

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) (h : Γ ⊢[PRAAx] a ≐ a) :
    Γ ⊢[PRAAx] (a ≐ zero ⟶ a ≐ a) := by
  fail_if_success ipra_enter [h] with [h]
  exact .impI h.wk

/-! ## `ipra_elim` checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (h : Γ ⊢[PRAAx] Fm.all (var 0 ≐ var 0)) (t : PTm n) :
    Γ ⊢[PRAAx] t ≐ t := by
  ipra_elim h at t

private example {n : ℕ} {Γ : List (Fm PTm n)} (t a : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (var 0 ≐ Syn.shift a ⟶ Syn.shift a ≐ var 0))
    (ha : Γ ⊢[PRAAx] t ≐ a) :
    Γ ⊢[PRAAx] a ≐ t := by
  ipra_elim h at t with [ha] using []

private example {n : ℕ} {Γ : List (Fm PTm n)} (t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (wrappedPred (var 0) (var 0))) :
    Γ ⊢[PRAAx] wrappedPred t t := by
  ipra_elim h at t using [wrappedPred]

section RepeatedElimination

variable {n : ℕ} {Γ : List (Fm PTm n)}

private example (a i j : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all ((var 0 ≐ Syn.shift a) ⟶
      Fm.all ((var 0 ≐ var 1) ⟶ (var 1 ≐ var 0))))
    (hi : Γ ⊢[PRAAx] i ≐ a) (hj : Γ ⊢[PRAAx] j ≐ i) :
    Γ ⊢[PRAAx] i ≐ j := by
  fail_if_success ipra_elim h at i at j with [hi, hj]
  fail_if_success ipra_elim h at i with [hi] at j with [hi]
  ipra_elim h at i with [hi] at j with [hj]

private def inner (i : PTm n) : Fm PTm n := .all ((var 0 ≐ Syn.shift i) ⟶ (Syn.shift i ≐ var 0))
private def outer (a : PTm n) : Fm PTm n := .all ((var 0 ≐ Syn.shift a) ⟶ inner (var 0))

private theorem subst_inner {m : ℕ} (σ : Fin n → PTm m) (i : PTm n) :
    (inner i).subst σ = inner (Syn.subst σ i) := by
  simp [inner, Syn.subst_up_shift]

private example (a i j : PTm n) (h : Γ ⊢[PRAAx] outer a)
    (hi : Γ ⊢[PRAAx] i ≐ a) (hj : Γ ⊢[PRAAx] j ≐ i) :
    Γ ⊢[PRAAx] i ≐ j := by
  ipra_elim h at i with [hi] using [outer, subst_inner]
    at j with [hj] using [inner]

-- The generated proof must not capture the local term named `intermediate`.
private example (intermediate : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (Fm.all (Fm.all (var 0 ≐ var 0)))) :
    Γ ⊢[PRAAx] intermediate ≐ intermediate := by
  ipra_elim h at intermediate at intermediate at intermediate

end RepeatedElimination

/-! ## `ipra_qfind_upto` and `ipra_qfind_at` checks (including `(by trivial)` QF default) -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] eqZero (zero * N) := by
  ipra_qfind_upto N with (eqZero (zero * var 0)) [eqZero]
  · exact zero_mul zero
  · ipra_step [_ih, _hlt] using [eqZero]
    exact zero_mul (succ (var 0))

private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] eqZero (zero * N) := by
  ipra_qfind_at N with (eqZero (zero * var 0)) [eqZero]
  · exact zero_mul zero
  · ipra_step [_ih] using [eqZero]
    exact zero_mul (succ (var 0))

private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] (N + zero ≐ N) := by
  ipra_qfind_at N with (var 0 + zero ≐ var 0) (by trivial) []
  · exact zero_add zero
  · ipra_step [ih]
    exact (succ_add (var 0) zero).eqTrans (congrSucc ih)

private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n)
    (h : Γ ⊢[PRAAx] zero + N ≐ N) :
    Γ ⊢[PRAAx] zero + N ≐ N := by
  fail_if_success ipra_qfind_at N with (Fm.all (var 0 ≐ var 0 ⋏ (Syn.shift (zero + var 0) ≐ Syn.shift (var 0))))
  exact h

private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n) :
    Γ ⊢[PRAAx] stepLaw N a := by
  ipra_qfind_upto N with (stepLaw (var 0) (Syn.shift a)) (⟨trivial, trivial⟩) only [subst_stepLaw]
  · exact .andI (.eqRefl _) (.eqRefl _)
  · exact .andI (.eqRefl _) Prf.hyp1.andE₂

-- The restricted form accepts both the standard substitutions alone and
-- a preliminary list of rules for the predicate and shifted parameters.
-- The modifier is contextual. The induction term can itself be named `only`.
private example {n : ℕ} {Γ : List (Fm PTm n)} (only : PTm n) :
    Γ ⊢[PRAAx] only + zero ≐ only := by
  ipra_qfind_at only with (var 0 + zero ≐ var 0) only
  · exact zero_add zero
  · exact (succ_add (var 0) zero).eqTrans (congrSucc Prf.hyp0)

private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n) :
    Γ ⊢[PRAAx] stepLaw N a := by
  ipra_qfind_at N with (stepLaw (var 0) (Syn.shift a)) (⟨trivial, trivial⟩) only [subst_stepLaw]
  · exact .andI (.eqRefl _) (.eqRefl _)
  · exact .andI (.eqRefl _) (.eqRefl _)

/-! ## `ipra_step`, `ipra_branch`, and `ipra_eqSubst` checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n) (ha : Γ ⊢[PRAAx] a ≐ a) :
    Γ ⊢[PRAAx] stepLaw N a := by
  ipra_qfind_upto N with (stepLaw (Syn.shift N) (Syn.shift a)) (by trivial)
  · exact .andI (.eqRefl _) ha
  · fail_if_success ipra_step [x, y, z]
    ipra_step [_ih, _hlt] with [ha]
    exact .andI (.eqRefl _) ha

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] Fm.all (Syn.shift a ≐ Syn.shift b) := by
  refine .orE (zero_or_succ a) ?_ ?_
  · ipra_branch _hz with [h]
    ipra_enter with [h]
    exact h
  · ipra_branch _hsucc with [h]
    exact .allI (by simpa [Fm.shift, Syn.shift] using h.shift)

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] a ≐ c) :
    Γ ⊢[PRAAx] b ≐ c := by
  ipra_eqSubst (var 0 ≐ Syn.shift c) using hab, h

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] a ≐ c) :
    Γ ⊢[PRAAx] b ≐ c := by
  ipra_eqSubst (var 0 ≐ Syn.shift c) using hab, h []

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] wrappedPred a c) :
    Γ ⊢[PRAAx] wrappedPred b c := by
  ipra_eqSubst (wrappedPred (var 0) (Syn.shift c)) using hab, h [wrappedPred]

end LeanProofs.IPRA.Checks.BinderTacticsTests
