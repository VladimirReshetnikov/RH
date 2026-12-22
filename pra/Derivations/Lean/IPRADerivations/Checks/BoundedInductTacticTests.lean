import IPRADerivations.Foundations.BoundedInductTactic

/-!
# Regression suite for `Foundations/BoundedInductTactic`

Standalone positive and negative checks covering:
* `ipra_binduct` with synthesized `BFm` on `.all`, `succ` bounds, nested `.all`, named `Fm`
  wrappers (`complexLaw`), bounded existentials (`hasWitness`), and `N`-free `Fm.shift`
  subformulas (`hiddenBounded`);
* `ipra_binduct_upto` with `ipra_step [ih, hlt]` on a bounded formula;
* `ipra_binduct N (A)` with an explicit `BFm` argument;
* `ipra_bdec` (synthesized and explicit `BFm`) for bounded `.all` and `.ex` formulas;
* negative `fail_if_success` checks for unbounded quantifiers and missing targets.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs true
set_option linter.unusedVariables true

namespace LeanProofs.IPRA.Checks.BoundedInductTacticTests

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)

section Helpers

private def nestedBound {n : ℕ} (N M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶ zero * var 0 ≐ zero))

ipra_subst nestedBound

private def complexLaw {n : ℕ} (a N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    (le (var 0) (Syn.shift N) ⟶
      (neg (var 0 ≐ succ (Syn.shift N)) ⋏ le (Syn.shift a) (Syn.shift a + var 0))))

ipra_subst complexLaw

private def hasWitness {n : ℕ} (B : PTm n) : Fm PTm n :=
  .ex (lt (var 0) (succ (Syn.shift B)) ⋏ (var 0 ≐ Syn.shift B))

ipra_subst hasWitness

private def hiddenBounded {n : ℕ} (a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift a) ⟶ var 0 + zero ≐ var 0)

-- The second definition needs the first generated rule under a binder.
private def nextBound {n : ℕ} (x : PTm n) := succ x
private def atNext {n : ℕ} (x : PTm n) : Fm PTm n :=
  .ex (var 0 ≐ Syn.shift (nextBound x))
ipra_subst [nextBound, atNext]

private example {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    (atNext x).subst σ = atNext (Syn.subst σ x) := by simp

-- Both definitions use an auxiliary term with no substitution rule of its own.
private def twiceBound {n : ℕ} (x : PTm n) := x + x
private def lowerBound {n : ℕ} (x : PTm n) := twiceBound (succ x)
private def upperBound {n : ℕ} (x : PTm n) := succ (twiceBound x)
ipra_subst [lowerBound, upperBound] {r} [twiceBound]

private example {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (lowerBound x) = lowerBound (Syn.subst σ x) := subst_lowerBound (r := m) σ x

private example {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (upperBound x) = upperBound (Syn.subst σ x) := subst_upperBound (r := m) σ x

-- Global simp can unfold the Euclidean recursion before the two-input rule fires.
private def commonBound {n : ℕ} (m y : PTm n) := gcd m y

ipra_subst commonBound {k} [Gcd.subst_gcd]

private example {n r : ℕ} (σ : Fin n → PTm r) (x y : PTm n) :
    Syn.subst σ (commonBound x y) = commonBound (Syn.subst σ x) (Syn.subst σ y) :=
  subst_commonBound (k := r) σ (m := x) (y := y)

-- Apply the outer gcd rule before the inner computation unfolds.
private def commonGuard {n : ℕ} (m y : PTm n) : Fm PTm n :=
  le (gcd (gcd m y) (succ y)) m

ipra_subst commonGuard {k} [↓Gcd.subst_gcd]

private example {n r : ℕ} (σ : Fin n → PTm r) (x y : PTm n) :
    (commonGuard x y).subst σ = commonGuard (Syn.subst σ x) (Syn.subst σ y) :=
  subst_commonGuard (k := r) σ (m := x) (y := y)

end Helpers

/-! ## Bounded syntax and its interpretation from a single predicate -/

ipra_bounded nestedBound (N M) as nestedCode nested_formula
ipra_bounded hasWitness (B) as witnessCode witness_formula

private def combined {n : ℕ} (N M : PTm n) := nestedBound N M ⋏ hasWitness (N + M)
ipra_bounded combined (N M) as combinedCode combined_formula using [nested_formula,witness_formula]

private example {n : ℕ} (N M : PTm n) :
    combinedCode N M = BFm.and (nestedCode N M) (witnessCode (N + M)) := rfl

private example {n : ℕ} (N M : PTm n) :
    LeanProofs.IPRA.Foundations.BoundedSyntax.formula (nestedCode N M) = nestedBound N M :=
  nested_formula N M

private example {n : ℕ} (N : PTm n) : BFm n := by
  fail_if_success ipra_reify (Fm.all (var 0 ≐ Syn.shift N)) using []
  fail_if_success ipra_reify (hasWitness N) using [nestedCode]
  exact witnessCode N

-- A bound can use a local function for the shift under a binder.
private example {n : ℕ} (N : PTm n) :
    (show BFm n from by
      ipra_reify (Fm.all (lt (var 0) ((fun t : PTm n => Syn.shift t) N) ⟶
        var 0 ≐ var 0)) using []) = .all N (.eq (var 0) (var 0)) := rfl

/-! ## Universal induction from the body of the goal -/

private example {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] .all (var 0 ≐ var 0) := by
  let P : Fm PTm (n + 1) := var 0 ≐ var 0
  change Γ ⊢[PRAAx] .all P
  ipra_binduct_all
  · exact .eqRefl _
  · ipra_step [ih]
    exact congrSucc ih

-- Only the outer universal quantifier is discharged by induction.
private example {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] .all (.all (var 0 ≐ var 0)) := by
  fail_if_success ipra_binduct_all
  exact .allI (.allI (.eqRefl _))

private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] N ≐ N := by
  fail_if_success ipra_binduct_all
  exact .eqRefl _

/-! ## `ipra_binduct` and `ipra_binduct_upto` positive checks -/

-- 1. Simple bounded `.all` invariant with `ipra_binduct N` and `ipra_step [ih]`
private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ var 0 + zero ≐ var 0) := by
  ipra_binduct N
  · ipra_enter [hi]
    exact .botE _ (lt_zero_absurd _ hi)
  · ipra_step [ih]
    ipra_enter [hi] with [ih]
    ipra_cases lt_or_eq_of_le (Order.le_of_lt_succ hi) as [hlt, heq] with [ih]
    · ipra_elim ih at (var 0) with [hlt]
    · exact add_zero (var 0)

-- 2. Nested `.all` with `succ (Syn.shift N)` bound
private example {n : ℕ} {Γ : List (Fm PTm n)} (N M : PTm n) :
    Γ ⊢[PRAAx] nestedBound N M := by
  ipra_binduct N
  · unfold nestedBound
    ipra_enter [hi, hj]
    exact zero_mul (var 0)
  · ipra_step [_ih]
    unfold nestedBound
    ipra_enter [hi, hj]
    exact zero_mul (var 0)

-- 3. Named `Fm` wrapper with `.all`, `succ`, `.imp`, `.not`, `.and`, `le`
private example {n : ℕ} {Γ : List (Fm PTm n)} (a N : PTm n) :
    Γ ⊢[PRAAx] complexLaw a N := by
  ipra_binduct N
  · unfold complexLaw
    ipra_enter [hi, _hle]
    exact .andI (.impI (succ_ne_zero' _ (Prf.hyp0.eqSymm.eqTrans
      (le_antisymm (Order.le_of_lt_succ hi.wk) (zero_le _))))) (le_add_right _ _)
  · ipra_step [_ih]
    unfold complexLaw
    ipra_enter [_hi, hle]
    refine .andI (.impI (lt_irrefl _ _ (le_congr Prf.hyp0 (.eqRefl _) hle.wk)))
      (le_add_right _ _)

-- 4. Bounded existential `.ex`
private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] hasWitness N := by
  ipra_binduct N
  · unfold hasWitness
    ipra_witness zero using [subst_lt]
    exact .andI (le_refl _) (.eqRefl _)
  · ipra_step [_ih]
    unfold hasWitness
    ipra_witness (succ (var 0)) using [subst_lt]
    exact .andI (le_refl _) (.eqRefl _)

-- 5. `N`-free `Fm.shift` subformula wrapping an unfolded bounded wrapper without `ipra_subst`
private example {n : ℕ} {Γ : List (Fm PTm n)} (N a : PTm n) :
    Γ ⊢[PRAAx] (zero * N ≐ zero ⋏ hiddenBounded a) := by
  ipra_binduct N
  · refine .andI (zero_mul zero) ?_
    unfold hiddenBounded
    ipra_enter [_hi]
    exact add_zero (var 0)
  · ipra_step [ih]
    exact .andI (zero_mul (succ (var 0))) ih.andE₂

-- 6. `ipra_binduct_upto N` + `ipra_step [ih, hlt]`
private example {n : ℕ} {Γ : List (Fm PTm n)} (N M : PTm n) (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ lt (var 0) (Syn.shift M)) := by
  ipra_binduct_upto N
  · ipra_enter [hi]
    exact .botE _ (lt_zero_absurd _ hi)
  · ipra_step [ih, hlt] with [hNM]
    ipra_enter [hi] with [ih, hlt, hNM]
    ipra_cases lt_or_eq_of_le (Order.le_of_lt_succ hi) as [hlow, heq] with [ih, hlt, hNM]
    · ipra_elim ih at (var 0) with [hlow] using [Syn.shift, Syn.subst_subst, Syn.up_succ]
    · exact lt_congr heq.eqSymm (.eqRefl _) (lt_of_lt_of_le hlt hNM)

-- 7. Explicit `BFm` argument `(A)`
private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ zero * var 0 ≐ zero) := by
  ipra_binduct N (.all (var 0) (.eq (zero * var 0) zero))
  · ipra_enter [_hi]
    exact zero_mul (var 0)
  · ipra_step [_ih]
    ipra_enter [_hi]
    exact zero_mul (var 0)

/-! ## `ipra_bdec` positive checks -/

-- 8a. Auto-synthesized `BFm` on nested `.all` + `.not` + `.and` + `le`
private example {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] complexLaw a b ⋎ neg (complexLaw a b) := by
  ipra_bdec

-- 8b. Auto-synthesized `BFm` on `.ex`
private example {n : ℕ} {Γ : List (Fm PTm n)} (b : PTm n) :
    Γ ⊢[PRAAx] hasWitness b ⋎ neg (hasWitness b) := by
  ipra_bdec

-- 8c. Explicit `BFm` on `.all`
private example {n : ℕ} {Γ : List (Fm PTm n)} (b : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift b) ⟶ zero * var 0 ≐ zero) ⋎
      neg (.all (lt (var 0) (Syn.shift b) ⟶ zero * var 0 ≐ zero)) := by
  ipra_bdec (.all b (.eq (zero * var 0) zero))

/-! ## Negative `fail_if_success` checks -/

-- 9. Unbounded `.all` fails `ipra_binduct` and `ipra_bdec`, and missing target fails `ipra_binduct`
private example {n : ℕ} {Γ : List (Fm PTm n)} (N M : PTm n)
    (hUnb : Γ ⊢[PRAAx] .all (var 0 + zero * Syn.shift N ≐ var 0))
    (hDec : Γ ⊢[PRAAx] .all (var 0 ≐ var 0) ⋎ neg (.all (var 0 ≐ var 0))) :
    Γ ⊢[PRAAx] (.all (var 0 + zero * Syn.shift N ≐ var 0) ⋏
      (.all (var 0 ≐ var 0) ⋎ neg (.all (var 0 ≐ var 0)))) := by
  let _ := M
  fail_if_success (have _ : Γ ⊢[PRAAx] .all (var 0 + zero * Syn.shift N ≐ var 0) := by ipra_binduct N)
  fail_if_success (have _ : Γ ⊢[PRAAx] complexLaw M N := by ipra_binduct M)
  fail_if_success (have _ : Γ ⊢[PRAAx] .all (var 0 ≐ var 0) ⋎ neg (.all (var 0 ≐ var 0)) := by ipra_bdec)
  exact .andI hUnb hDec

/-! ## Arity-independent instances in induction and bounded quantifier bounds -/

private class UniformOperation where
  op {n : ℕ} : PTm n → PTm n
  subst_op {n m : ℕ} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (op x) = op (Syn.subst σ x)

open UniformOperation

private example [UniformOperation] {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] op N ≐ op N := by
  ipra_binduct N using [subst_op]
  · exact .eqRefl _
  · exact .eqRefl _

private example [UniformOperation] {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] op N ≐ op N := by
  ipra_binduct_upto N using [subst_op]
  · exact .eqRefl _
  · exact .eqRefl _

-- Lowering the bound through the binder must preserve the same instance.
private example [UniformOperation] {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (op (Syn.shift N)) ⟶ var 0 ≐ var 0) ⋎
      neg (.all (lt (var 0) (op (Syn.shift N)) ⟶ var 0 ≐ var 0)) := by
  ipra_bdec using [Syn.shift, subst_op]

-- Unfolding a formula can expose nested lets above and below a bounded binder.
private def nestedLet {n : ℕ} (N : PTm n) :=
  let k := succ N
  Fm.all (let b := Syn.shift k
          lt (var 0) b ⟶ (let i := var 0 + b
                          i ≐ i))

private example {n : ℕ} {Γ : List (Fm PTm n)} (N : PTm n) :
    Γ ⊢[PRAAx] nestedLet N ⋎ neg (nestedLet N) := by
  ipra_bdec

end LeanProofs.IPRA.Checks.BoundedInductTacticTests
