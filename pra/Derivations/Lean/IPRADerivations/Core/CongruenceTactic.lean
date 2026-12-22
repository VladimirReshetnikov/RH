import IPRADerivations.Core.Basic

/-!
# Congruence and equality transport in all arguments

`Prf.eqCongr t h` derives `t[σ] ≐ t[σ']` from derivations `h i : Γ ⊢ σ i ≐ σ' i`, and `Prf.eqSubst φ σ σ' h`
transports a formula derivation along the same equations.
The congruence tactics match each derivation to a variable and push both substitutions
through the term or formula. For a function application, supply the equations in argument order.

    theorem f_congr (ha : Γ ⊢ a ≐ a') (hb : Γ ⊢ b ≐ b') : Γ ⊢ f a b ≐ f a' b' := by
      ipra_congr_app f [ha, hb]

* `EqPair Γ` and `eqPairOf h` pack a derived equation with its two sides, so that a vector of derivations determines
  both substitutions;
* `eqCongrPairs t v` is `Prf.eqCongr` for such a vector;
* `eqSubstPairs φ v h` and `eqSubstPairs_of_eq` specialize `Prf.eqSubst` to such a vector;
* `ipra_congr_app f [h₀, …, h_{k−1}]` builds the template `f (var 0) … (var (k − 1))` in
  argument order. Put a fixed prefix of parameters in parentheses, as in `ipra_congr_app (f k) [ha, hb]`.
  For repeated, reordered or nested variables, use an explicit template.
* `ipra_congr t with [h₀, …, h_{k−1}]` closes a goal `Γ ⊢ s ≐ s'` whose sides are `t` at the left and right sides
  of the `hᵢ`, up to `simp` using `Matrix.cons_val` at any arity (the lemmas `subst_f` that push substitutions
  through defined terms are simp lemmas); `ipra_congr t with [h₀, …] using [l₁, …]` adds simp lemmas, for
  definitions to be unfolded. A derivation whose statement is not literally the one meant is given as
  `(show Γ ⊢ a ≐ b from h)`;
* `ipra_eqSubsts φ with [h₀, …, h_{k−1}] from raw` transports `raw : Γ ⊢ s` (matching `φ[a₀, …]`) to `Γ ⊢ s'`
  (matching `φ[b₀, …]`) along `hᵢ : Γ ⊢ aᵢ ≐ bᵢ`, optionally `using [l₁, …]`;
* `vec6_5`, …: legacy entries of vector literals for six to twelve variables, retained for explicit callers.
-/

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A derived equation with its sides. -/
structure EqPair (Γ : List (Fm PTm n)) where
  /-- The left side. -/
  lhs : PTm n
  /-- The right side. -/
  rhs : PTm n
  /-- The derivation. -/
  eq : Γ ⊢[PRAAx] lhs ≐ rhs

/-- Congruence of a term in all its variables, for a vector of derived equations. -/
theorem eqCongrPairs {k : ℕ} (t : PTm k) (v : Fin k → EqPair Γ) :
    Γ ⊢[PRAAx] Syn.subst (fun i => (v i).lhs) t ≐ Syn.subst (fun i => (v i).rhs) t :=
  Prf.eqCongr t fun i => (v i).eq

/-- Pack a derived equation into an `EqPair`. -/
abbrev eqPairOf {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : EqPair Γ := ⟨a, b, h⟩

/-- Formula equality transport in all variables, for a vector of derived equations. -/
theorem eqSubstPairs {k : ℕ} (φ : Fm PTm k) (v : Fin k → EqPair Γ)
    (h : Γ ⊢[PRAAx] φ.subst (fun i => (v i).lhs)) :
    Γ ⊢[PRAAx] φ.subst (fun i => (v i).rhs) :=
  Prf.eqSubst φ (fun i => (v i).lhs) (fun i => (v i).rhs) (fun i => (v i).eq) h

/-- Formula equality transport with explicit source and target normalization equalities. -/
theorem eqSubstPairs_of_eq {k : ℕ} (φ : Fm PTm k) (v : Fin k → EqPair Γ) {src dst : Fm PTm n}
    (hs : φ.subst (fun i => (v i).lhs) = src) (hd : φ.subst (fun i => (v i).rhs) = dst)
    (h : Γ ⊢[PRAAx] src) : Γ ⊢[PRAAx] dst :=
  hd ▸ eqSubstPairs φ v (hs.symm ▸ h)

/-! Legacy entries of vector literals beyond the fifth (retained for existing explicit callers). -/

theorem vec6_5 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl
theorem vec7_5 {α : Type*} (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 5 = f := rfl
theorem vec7_6 {α : Type*} (a b c d e f g : α) : (![a, b, c, d, e, f, g] : Fin 7 → α) 6 = g := rfl
theorem vec8_5 {α : Type*} (a b c d e f g h : α) : (![a, b, c, d, e, f, g, h] : Fin 8 → α) 5 = f := rfl
theorem vec8_6 {α : Type*} (a b c d e f g h : α) : (![a, b, c, d, e, f, g, h] : Fin 8 → α) 6 = g := rfl
theorem vec8_7 {α : Type*} (a b c d e f g h : α) : (![a, b, c, d, e, f, g, h] : Fin 8 → α) 7 = h := rfl
theorem vec9_5 {α : Type*} (a b c d e f g h i : α) : (![a, b, c, d, e, f, g, h, i] : Fin 9 → α) 5 = f := rfl
theorem vec9_6 {α : Type*} (a b c d e f g h i : α) : (![a, b, c, d, e, f, g, h, i] : Fin 9 → α) 6 = g := rfl
theorem vec9_7 {α : Type*} (a b c d e f g h i : α) : (![a, b, c, d, e, f, g, h, i] : Fin 9 → α) 7 = h := rfl
theorem vec9_8 {α : Type*} (a b c d e f g h i : α) : (![a, b, c, d, e, f, g, h, i] : Fin 9 → α) 8 = i := rfl
theorem vec10_5 {α : Type*} (a b c d e f g h i j : α) : (![a, b, c, d, e, f, g, h, i, j] : Fin 10 → α) 5 = f := rfl
theorem vec10_6 {α : Type*} (a b c d e f g h i j : α) : (![a, b, c, d, e, f, g, h, i, j] : Fin 10 → α) 6 = g := rfl
theorem vec10_7 {α : Type*} (a b c d e f g h i j : α) : (![a, b, c, d, e, f, g, h, i, j] : Fin 10 → α) 7 = h := rfl
theorem vec10_8 {α : Type*} (a b c d e f g h i j : α) : (![a, b, c, d, e, f, g, h, i, j] : Fin 10 → α) 8 = i := rfl
theorem vec10_9 {α : Type*} (a b c d e f g h i j : α) : (![a, b, c, d, e, f, g, h, i, j] : Fin 10 → α) 9 = j := rfl
theorem vec11_5 {α : Type*} (a b c d e f g h i j k : α) : (![a, b, c, d, e, f, g, h, i, j, k] : Fin 11 → α) 5 = f := rfl
theorem vec11_6 {α : Type*} (a b c d e f g h i j k : α) : (![a, b, c, d, e, f, g, h, i, j, k] : Fin 11 → α) 6 = g := rfl
theorem vec11_7 {α : Type*} (a b c d e f g h i j k : α) : (![a, b, c, d, e, f, g, h, i, j, k] : Fin 11 → α) 7 = h := rfl
theorem vec11_8 {α : Type*} (a b c d e f g h i j k : α) : (![a, b, c, d, e, f, g, h, i, j, k] : Fin 11 → α) 8 = i := rfl
theorem vec11_9 {α : Type*} (a b c d e f g h i j k : α) : (![a, b, c, d, e, f, g, h, i, j, k] : Fin 11 → α) 9 = j := rfl
theorem vec11_10 {α : Type*} (a b c d e f g h i j k : α) : (![a, b, c, d, e, f, g, h, i, j, k] : Fin 11 → α) 10 = k := rfl
theorem vec12_5 {α : Type*} (a b c d e f g h i j k l : α) : (![a, b, c, d, e, f, g, h, i, j, k, l] : Fin 12 → α) 5 = f := rfl
theorem vec12_6 {α : Type*} (a b c d e f g h i j k l : α) : (![a, b, c, d, e, f, g, h, i, j, k, l] : Fin 12 → α) 6 = g := rfl
theorem vec12_7 {α : Type*} (a b c d e f g h i j k l : α) : (![a, b, c, d, e, f, g, h, i, j, k, l] : Fin 12 → α) 7 = h := rfl
theorem vec12_8 {α : Type*} (a b c d e f g h i j k l : α) : (![a, b, c, d, e, f, g, h, i, j, k, l] : Fin 12 → α) 8 = i := rfl
theorem vec12_9 {α : Type*} (a b c d e f g h i j k l : α) : (![a, b, c, d, e, f, g, h, i, j, k, l] : Fin 12 → α) 9 = j := rfl
theorem vec12_10 {α : Type*} (a b c d e f g h i j k l : α) : (![a, b, c, d, e, f, g, h, i, j, k, l] : Fin 12 → α) 10 = k := rfl
theorem vec12_11 {α : Type*} (a b c d e f g h i j k l : α) : (![a, b, c, d, e, f, g, h, i, j, k, l] : Fin 12 → α) 11 = l := rfl

end LeanProofs.IPRA

/-- `ipra_congr t with [h₀, …, h_{k−1}]` derives `t[a₀, …] ≐ t[b₀, …]` from `hᵢ : Γ ⊢ aᵢ ≐ bᵢ`, for a template
`t : PTm k` written with `var 0, …, var (k − 1)`. -/
syntax "ipra_congr " term " with " "[" term,* "]" (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_congr $t with [$hs,*] $[using [$ls,*]]?) => do
      let pairs ← hs.getElems.mapM fun h => `((⟨_, _, $h⟩ : LeanProofs.IPRA.EqPair _))
      let k := Lean.Syntax.mkNumLit (toString hs.getElems.size)
      let extra : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
        | some ls => ls.getElems
        | none => #[]
      `(tactic| (
          let tm : LeanProofs.ConciseIPRA.PTm $k := $t
          simpa [tm, Matrix.cons_val, $extra,*] using
            LeanProofs.IPRA.eqCongrPairs tm ![$pairs,*]))

/-- `ipra_congr_app f [ha, hb]` abbreviates `ipra_congr (f (var 0) (var 1)) with [ha, hb]`.
Supply one derivation per argument, in order, including `.eqRefl x` for an unchanged argument.
For fixed parameters such as a coefficient or a summand, use `ipra_congr_app (f k) [ha, hb]`. -/
syntax "ipra_congr_app " term:max " [" term,+ "]" (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_congr_app $f:term [$hs,*] $[using [$ls,*]]?) => do
      let mut args : Array Lean.Term := #[]
      for i in [:hs.getElems.size] do
        let idx := Lean.Syntax.mkNumLit (toString i)
        args := args.push (← `(LeanProofs.ConciseIPRA.Syn.var $idx))
      `(tactic| ipra_congr ($f $args*) with [$hs,*] $[using [$ls,*]]?)

/-- `ipra_eqSubsts φ with [h₀, …, h_{k−1}] from raw` transports `raw : Γ ⊢ φ[a₀, …]` to
`Γ ⊢ φ[b₀, …]` along `hᵢ : Γ ⊢ aᵢ ≐ bᵢ`, for a formula template `φ : Fm PTm k` written with
`var 0, …, var (k − 1)`. -/
syntax "ipra_eqSubsts " term " with " "[" term,* "]" " from " term
  (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_eqSubsts $φ with [$hs,*] from $raw $[using [$ls,*]]?) => do
      let pairs ← hs.getElems.mapM fun h => `((⟨_, _, $h⟩ : LeanProofs.IPRA.EqPair _))
      let k := Lean.Syntax.mkNumLit (toString hs.getElems.size)
      let extra : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) := match ls with
        | some ls => ls.getElems
        | none => #[]
      `(tactic| (
          let φm : LeanProofs.ConciseIPRA.Fm LeanProofs.ConciseIPRA.PTm $k := $φ
          simpa [φm, Matrix.cons_val, $extra,*] using
            LeanProofs.IPRA.eqSubstPairs φm ![$pairs,*]
              (by simpa [φm, Matrix.cons_val, $extra,*] using $raw)))
