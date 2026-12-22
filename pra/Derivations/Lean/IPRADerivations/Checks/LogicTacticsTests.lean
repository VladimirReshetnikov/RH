import IPRADerivations.Core.Conjunction
import IPRADerivations.Core.BindTactic

/-!
# Regression suite for `Core/LogicTactics`, `Core/Chain` and `Core/Conjunction`

Standalone positive and negative regression checks cover the following forms.

* `ipra_bind` with one or two indices and rejection of mismatched binder counts
* `ipra_chain` with forward and reverse steps, explicit relations, holes and mismatched endpoints
* `ipra_and` with two entries, a nested conjunct, proof holes and out-of-order terms
* `ipra_tauto`: intuitionistic tautologies, nested `⋏`/`⋎`/`⟶`/`neg`/`⊥` destructuring,
  sequent harvesting, `[]` and 1–2 `Fm.shift` weakening, equality-graph BFS (`eqRefl`/
  `eqSymm`/`eqTrans`), `using [...]` def unfolding, meta `∧`, and `fail_if_success` checks;
* `ipra_wk`: `*` and explicit `[h, h' := e]` weakening across `.wk`, `[]`, and 1–2 shifts
  (`Order.shift_*` / `Prf.shift`) without simplifying the goal;
* `ipra_rcases`: 3-way `|` splits, nested `⟨a | b, c⟩`, `Fm.ex` destructuring, `_`
  wildcards, `with *` / `with [...]`, and negative checks;
* `ipra_split` / `ipra_split!`: single and nested `⋏`/`∧` splitting;
* `ipra_enter_only`: goal-preserving binder entry with `with *` and `with [h' := e]`;
* `ipra_scope`: 1-binder, `_` wildcard, and 2-binder `let`-transparent scope setup;
* `ipra_by_contra` / `ipra_by_cases`: constructive QF DNE / excluded middle with `with *`,
  explicit QF proofs, and `fail_if_success` on quantified formulas.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.LogicTacticsTests

open_ipra
open LeanProofs.ConciseIPRA
open ConciseIPRA.PTm (zero)
open Syn
open scoped Fm

section Fixtures

private def conjAlias {n : ℕ} (A B : Fm PTm n) : Fm PTm n := A ⋏ B

private def myPred {n : ℕ} (a b : PTm n) : Fm PTm n := le a b

end Fixtures

/-! ## `ipra_tauto`: sequents, tautologies, weakening, equality BFS, and negative checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (ψ A B C D : Fm PTm n) :
    (ψ :: (A ⋏ B ⋏ C) :: D :: Γ) ⊢[PRAAx] (C ⋏ A) ⋏ (B ⋎ D) := by
  ipra_tauto

private example {n : ℕ} {Γ : List (Fm PTm n)} (A B C : Fm PTm n) :
    (Γ ⊢[PRAAx] (A ⋏ B ⟶ C) ⟶ (A ⟶ B ⟶ C)) ∧
    (Γ ⊢[PRAAx] (A ⟶ B ⟶ C) ⟶ (A ⋏ B ⟶ C)) ∧
    (Γ ⊢[PRAAx] (A ⟶ B) ⟶ (neg B ⟶ neg A)) ∧
    (Γ ⊢[PRAAx] A ⟶ neg (neg A)) ∧
    (Γ ⊢[PRAAx] neg (A ⋎ B) ⟶ neg A ⋏ neg B) ∧
    (Γ ⊢[PRAAx] (neg A ⋏ neg B) ⟶ neg (A ⋎ B)) ∧
    (Γ ⊢[PRAAx] (neg A ⋎ neg B) ⟶ neg (A ⋏ B)) := by
  ipra_tauto

-- Empty-context `[]`, 1-shift, 2-shift, `with [...]` meta `∧`, and `using` def unfolding
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) (A B : Fm PTm (n + 2))
    (hEmpty : [] ⊢[PRAAx] A ⟶ B) (hEq : Γ ⊢[PRAAx] a ≐ b)
    (hMeta : ((Γ ⊢[PRAAx] conjAlias (A := a ≐ b) (B := c ≐ d)) ∧
      ((Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] A))) :
    (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx]
      ((Syn.shift (Syn.shift a) ≐ Syn.shift (Syn.shift b)) ⋏ B) := by
  have _ := hEmpty; have _ := hEq
  ipra_tauto with [hMeta] using [conjAlias]

-- Equality-graph BFS (`nonzero_from_code`, `different_from_codes`, 3-hop symm/trans) and `botE`
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n) (φ ψ : Fm PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ c) (hb : Γ ⊢[PRAAx] b ≐ d)
    (hnb : Γ ⊢[PRAAx] neg (b ≐ zero))
    (hcd : Γ ⊢[PRAAx] neg (c ≐ d))
    (hcb : Γ ⊢[PRAAx] c ≐ b) :
    (Γ ⊢[PRAAx] neg (a ≐ zero)) ∧ (Γ ⊢[PRAAx] neg (a ≐ b)) ∧ (Γ ⊢[PRAAx] a ≐ d) ∧
    (Γ ⊢[PRAAx] neg φ ⟶ φ ⟶ ψ) := by
  have _ := ha; have _ := hb; have _ := hnb; have _ := hcd; have _ := hcb
  ipra_tauto

-- 3-way `⋎` forward/left splitting and negative `fail_if_success` checks
private example {n : ℕ} {Γ : List (Fm PTm n)} (A B C D : Fm PTm n)
    (hOr : Γ ⊢[PRAAx] A ⋎ B ⋎ C)
    (hAC : Γ ⊢[PRAAx] A ⟶ D) (hBC : Γ ⊢[PRAAx] B ⟶ D) (hCC : Γ ⊢[PRAAx] C ⟶ D) :
    Γ ⊢[PRAAx] D := by
  have _ := hOr; have _ := hAC; have _ := hBC; have _ := hCC
  fail_if_success (have _ : Γ ⊢[PRAAx] neg (neg A) ⟶ A := by ipra_tauto)
  fail_if_success (have _ : Γ ⊢[PRAAx] A ⋎ B := by ipra_tauto)
  fail_if_success (have _ : Γ ⊢[PRAAx] A := by ipra_tauto)
  ipra_tauto

/-! ## `ipra_wk`: auto-weakening, `Order.shift_*`, 2-shift, and goal preservation -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (ψ₁ ψ₂ : Fm PTm (n + 1)) (a b : PTm n)
    (hEmpty : ([] : List (Fm PTm (n + 1))) ⊢[PRAAx] zero ≐ zero)
    (hEq : Γ ⊢[PRAAx] a ≐ b)
    (hOne : Γ ⊢[PRAAx] le one a)
    (hLt : Γ ⊢[PRAAx] lt a b) :
    (ψ₁ :: ψ₂ :: Γ.map Fm.shift) ⊢[PRAAx] (Syn.shift a + zero ≐ Syn.shift b + zero) ⋏
      (le one (Syn.shift a) ⋏ lt (Syn.shift a) (Syn.shift b) ⋏ (zero ≐ zero)) := by
  ipra_wk *
  refine .andI (congrAdd hEq (.eqRefl zero)) (.andI hOne (.andI hLt hEmpty))

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (χ : Fm PTm (n + 2))
    (hEq : Γ ⊢[PRAAx] a ≐ b) (hLe : Γ ⊢[PRAAx] le a b) :
    (χ :: (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx]
      (Syn.shift (Syn.shift a) ≐ Syn.shift (Syn.shift b)) ⋏
        le (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift b)) := by
  ipra_wk [hEq, hLe' := hLe]
  exact .andI hEq hLe'

/-! ## `ipra_rcases`: 3-way disjunctions, nested tuples, existentials, and negative checks -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (A B C D R : Fm PTm n)
    (hDisj : Γ ⊢[PRAAx] (A ⋏ B) ⋎ ((C ⋏ A) ⋎ (B ⋏ D)))
    (h1 : Γ ⊢[PRAAx] A ⟶ B ⟶ R)
    (h2 : Γ ⊢[PRAAx] C ⟶ A ⟶ R)
    (h3 : Γ ⊢[PRAAx] B ⟶ D ⟶ R) :
    Γ ⊢[PRAAx] R := by
  have _ := h1; have _ := h2; have _ := h3
  ipra_rcases hDisj as ⟨ha, hb⟩ | ⟨hc, ha⟩ | ⟨hb, _⟩ with *
  · exact (h1.impE ha).impE hb
  · exact (h2.impE hc).impE ha
  · ipra_tauto

-- Nested `⟨a | b, c⟩` and existential `Fm.ex` destructuring
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n) (A B : Fm PTm n)
    (P Q : Fm PTm (n + 1))
    (hMix : Γ ⊢[PRAAx] (a ≐ b ⋎ b ≐ c) ⋏ A)
    (hExPair : Γ ⊢[PRAAx] (P ⋏ Q).ex)
    (hExOne : Γ ⊢[PRAAx] P.ex)
    (hUse : (P :: Γ.map Fm.shift) ⊢[PRAAx] B.shift)
    (hOuter : Γ ⊢[PRAAx] B) :
    Γ ⊢[PRAAx] ((a ≐ b ⋎ b ≐ c) ⋏ A) ⋏ (B ⋏ B) := by
  have _ := hUse; have _ := hOuter
  refine .andI ?_ (.andI ?_ ?_)
  · fail_if_success (ipra_rcases hMix as _ | _)
    ipra_rcases hMix as ⟨hl | hr, _ha⟩ with *
    · exact .andI (.orI₁ hl) _ha
    · exact .andI (.orI₂ hr) _ha
  · ipra_rcases hExPair as ⟨_hp, _hq⟩ with *
    exact hOuter
  · ipra_rcases hExOne as hp with [hUse]
    have _ := hp
    exact hUse

/-! ## `ipra_chain` links consecutive endpoints and leaves missing steps as goals. -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) (hcb : Γ ⊢[PRAAx] c ≐ b) (hcd : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] a ≐ d := by
  fail_if_success exact ipra_chain [hab, hcb, hcd]
  refine ipra_chain [hab, ?_, hcd]
  exact hcb.eqSymm

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) (hcb : Γ ⊢[PRAAx] c ≐ b) (hcd : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] a ≐ d := by
  fail_if_success exact ipra_chain Prf.eqTrans [hab, ← hcb, hcd]
  have back : Γ ⊢[PRAAx] d ≐ a :=
    ipra_chain Prf.eqTrans with Prf.eqSymm [← hcd, hcb, ← hab]
  have _ := back
  refine ipra_chain [hab, <- ?_, hcd]
  exact hcb

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c d e : PTm n)
    (hab : Γ ⊢[PRAAx] le a b) (hbc : Γ ⊢[PRAAx] le b c)
    (hcd : Γ ⊢[PRAAx] le c d) (hde : Γ ⊢[PRAAx] le d e) :
    Γ ⊢[PRAAx] le a e := by
  fail_if_success exact ipra_chain [hab, hbc, hcd, hde]
  fail_if_success exact ipra_chain le_trans [hab, ← hbc, hcd, hde]
  exact ipra_chain le_trans [hab, hbc, ipra_chain le_trans [hcd, hde]]

/-! ## `ipra_and` preserves each supplied proof as a single conjunct. -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (A B C D : Fm PTm n)
    (ha : Γ ⊢[PRAAx] A) (hb : Γ ⊢[PRAAx] B) (hc : Γ ⊢[PRAAx] C) (hd : Γ ⊢[PRAAx] D) :
    Γ ⊢[PRAAx] (A ⋏ B) ⋏ C ⋏ D := by
  fail_if_success exact ipra_and [ipra_and [ha, hb], hd, hc]
  refine ipra_and [ipra_and [ha, hb], ?_, hd]
  exact hc

/-! ## `ipra_split` and `ipra_split!` -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (A B C D : Fm PTm n)
    (ha : Γ ⊢[PRAAx] A) (hb : Γ ⊢[PRAAx] B) (hc : Γ ⊢[PRAAx] C) (hd : Γ ⊢[PRAAx] D) :
    (Γ ⊢[PRAAx] ((A ⋏ B) ⋏ (C ⋏ D))) ∧ (Γ ⊢[PRAAx] A) := by
  fail_if_success (have _ : Γ ⊢[PRAAx] A := by ipra_split)
  ipra_split
  · ipra_split!
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · exact ha

/-! ## `ipra_enter_only`: goal-preserving binder entry with `with *` and `with [h' := e]` -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b c : PTm n)
    (hab : Γ ⊢[PRAAx] a ≐ b) (hle : Γ ⊢[PRAAx] myPred b c) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶
      ((Syn.shift a + zero ≐ Syn.shift b + zero) ⋏ myPred (Syn.shift b) (Syn.shift c))) := by
  ipra_enter_only [hlt] with * using [myPred]
  have _ := hlt
  have hle' : (lt (var 0) (Syn.shift a) :: Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift b) (Syn.shift c) := hle
  exact .andI (congrAdd hab (.eqRefl zero)) hle'

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] Fm.all (Syn.shift a ≐ zero ⟶ (Syn.shift a + zero ≐ Syn.shift b + zero)) := by
  ipra_enter_only [hp] with [h' := hab]
  have _ := hp
  exact congrAdd h' (.eqRefl zero)

-- The first premise is underneath a context shift after entering the second binder.
private example {n : ℕ} {Γ : List (Fm PTm n)} (A : Fm PTm n) (h : Γ ⊢[PRAAx] A)
    (P : Fm PTm (n + 1)) (Q R : Fm PTm (n + 2)) :
    Γ ⊢[PRAAx] Fm.all (P ⟶ Fm.all (Q ⟶ R ⟶
      (Fm.shift P ⋏ Q ⋏ R ⋏ Fm.shift (Fm.shift A)))) := by
  ipra_enter_only [hp, hq, hr] with [h]
  exact .andI hp (.andI hq (.andI hr h))

/-! ## `ipra_bind` pairs each new index with a premise. -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶ lt (var 0) (Syn.shift b)) := by
  fail_if_success ipra_bind i i
  ipra_bind i hi with [hab := h] shifting [a, c := b]
  have hlt : _ ⊢[PRAAx] lt i a' := hi
  exact lt_congr (.eqRefl i) (show _ ⊢[PRAAx] a' ≐ c from hab) hlt

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift a)) ⟶
      lt (var 0) (var 1) ⟶ (lt (var 0) (var 1) ⋏ lt (var 1) (Syn.shift (Syn.shift a))))) := by
  fail_if_success ipra_bind i hi
  ipra_bind i hi, j hj shifting [a]
  have smaller : _ ⊢[PRAAx] lt j i := hj
  exact .andI smaller (show _ ⊢[PRAAx] lt i a' from hi)

-- An existing outer variable cannot supply a missing quantifier.
private example {n : ℕ} {Γ : List (Fm PTm (n + 1))} (A : Fm PTm (n + 1)) :
    Γ ⊢[PRAAx] A ⟶ A := by
  fail_if_success ipra_bind i h
  exact .impI Prf.hyp0

/-! ## `ipra_scope`: 1-binder, wildcard `_`, and 2-binder `let`-transparent scopes -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶ (Syn.shift a ≐ Syn.shift a) ⋏ (Syn.shift b ≐ Syn.shift b)) := by
  ipra_enter_only [hlt]
  ipra_scope i sh Δ shifting [a, b₁ := b]
  have _ := hlt
  change Δ ⊢[PRAAx] (sh a ≐ sh a) ⋏ (b₁ ≐ b₁)
  have _ : i = var 0 := rfl
  exact .andI (.eqRefl a') (.eqRefl _)

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶ (Syn.shift a ≐ Syn.shift a)) := by
  ipra_enter_only [hlt]
  ipra_scope _ sh Δ
  have _ := hlt
  change Δ ⊢[PRAAx] sh a ≐ sh a
  exact .eqRefl _

private example {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm n) :
    Γ ⊢[PRAAx] Fm.all (Fm.all
      ((var 0 + Syn.shift (Syn.shift a) ≐ var 0 + Syn.shift (Syn.shift a)) ⋏
       (var (Fin.succ (0 : Fin (n + 1))) ≐ var (Fin.succ (0 : Fin (n + 1)))))) := by
  ipra_enter_only
  ipra_scope [r, i] sh Δ shifting [a]
  have _ : r = var (Fin.succ (0 : Fin (n + 1))) := rfl
  have _ : i = var 0 := rfl
  change Δ ⊢[PRAAx] (i + a' ≐ i + sh a) ⋏ (r ≐ r)
  ipra_split
  · exact .eqRefl _
  · exact .eqRefl _

-- A goal may already be elaborated at the literal arity 2.
private example {Γ : List (Fm PTm 2)} (a : PTm 1) :
    Γ ⊢[PRAAx] var 0 + Syn.shift a ≐ var 0 + Syn.shift a := by
  ipra_scope i sh Δ shifting [a]
  change Δ ⊢[PRAAx] i + a' ≐ i + sh a
  exact .eqRefl _

private example {Γ : List (Fm PTm 2)} (a : PTm 0) :
    Γ ⊢[PRAAx] var 1 + Syn.shift (Syn.shift a) ≐ var 1 + Syn.shift (Syn.shift a) := by
  ipra_scope [r, i] sh Δ shifting [a]
  have _ : i = var 0 := rfl
  change Δ ⊢[PRAAx] r + a' ≐ r + sh a
  exact .eqRefl _

private example {Γ : List (Fm PTm 0)} : Γ ⊢[PRAAx] zero ≐ zero := by
  fail_if_success ipra_scope _ _ _
  exact .eqRefl _

private example {Γ : List (Fm PTm 1)} : Γ ⊢[PRAAx] zero ≐ zero := by
  fail_if_success ipra_scope [r, i] sh Δ
  exact .eqRefl _

/-! ## `ipra_by_contra` and `ipra_by_cases`: QF DNE and excluded middle -/

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) (A : Fm PTm n) (hAQF : A.QF)
    (h1 : Γ ⊢[PRAAx] neg (a ≐ b) ⟶ neg (le a b))
    (h2 : Γ ⊢[PRAAx] A ⟶ (a ≐ b))
    (h3 : Γ ⊢[PRAAx] neg A ⟶ (a ≐ b))
    (h4 : Γ ⊢[PRAAx] neg (a ≐ b) ⟶ neg (lt b a)) :
    (Γ ⊢[PRAAx] le a b ⟶ a ≐ b) ∧ (Γ ⊢[PRAAx] a ≐ b) ∧
      (Γ ⊢[PRAAx] lt b a ⟶ (a ≐ b ⋏ le a b)) := by
  have _ := h1; have _ := h2; have _ := h3; have _ := h4; have _ := hAQF
  fail_if_success (have _ : Γ ⊢[PRAAx] Fm.all (var 0 ≐ var 0) := by ipra_by_contra hQ)
  ipra_split!
  · refine .impI ?_
    ipra_by_contra hNot with *
    exact .impE (.impE h1 hNot) Prf.hyp1
  · ipra_by_cases hA : A (hAQF) with *
    · exact .impE h2 hA
    · exact .impE h3 hA
  · refine .impI ?_
    ipra_by_cases hEq : (a ≐ b) with *
    · exact .andI hEq (le_congr (.eqRefl _) hEq (le_refl a))
    · exact .botE _ (.impE (.impE h4 hEq) Prf.hyp1)

private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n)
    (h1 : Γ ⊢[PRAAx] myPred a b ⟶ (a ≐ b))
    (h2 : Γ ⊢[PRAAx] neg (myPred a b) ⟶ (a ≐ b)) :
    Γ ⊢[PRAAx] a ≐ b := by
  have _ := h1; have _ := h2
  ipra_by_cases hP : myPred a b (by dsimp only [myPred]; trivial) with *
  · exact .impE h1 hP
  · exact .impE h2 hP

private example {n : ℕ} {Γ : List (Fm PTm n)} (ψ : Fm PTm n) (a b : PTm n)
    (heq : Γ ⊢[PRAAx] a ≐ b) (hle : Γ ⊢[PRAAx] le a b) :
    (ψ :: Γ) ⊢[PRAAx] (a ≐ b) ⋏ le a b := by
  have _ := hle
  ipra_by_cases h : (a ≐ b)
  · ipra_wk
    exact .andI h hle
  · ipra_wk
    exact .andI heq hle

end LeanProofs.IPRA.Checks.LogicTacticsTests
