import IPRADerivations.Foundations.DivisionBounds
import IPRADerivations.AnalyticNumberTheory.Riemann.CallReading
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.Division

/-!
# The packet's division is the library's division

The packet language divides by a bounded search,

    quotientR(a, b) = max_{i ≤ a} i · [i·b ≤ a]   (b ≥ 1),     quotientR(a, 0) = 0,

and builds `modE` and `digitE` on it; the polynomial words of the factor count (`residueWord`,
`monicAt`, `productEquals`, `divides`) all go through it. This module proves inside iPRA that, at
every positive divisor, the compiled quotient is the library's `quo` (`quotient_eq_at`), and
`modE` is the library's `rem` (`mod_eq_at`). Then every statement of `Core/Division` applies to
the compiled terms. The proof is one quantifier-free induction on the running maximum, as for
the binary logarithm (`Riemann/LogReading`), with `2^i` replaced by `i·b`. Uniqueness of the quotient
(`Division.le_quo_of_mul_le`, `Division.quo_lt_of_lt_mul`) identifies the two.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The compiled quotient as a ternary symbol -/

/-- The body `i · [i·b ≤ a]` of `quotientR`. -/
abbrev quoBody : E ["i", "a", "b"] := v "i" * leB (v "i" * v "b") (v "a")

/-- The running maximum of `quotientR`: `quoAgg(J, a, b) = max_{i < J} i · [i·b ≤ a]`. -/
abbrev quoAgg : PR 3 :=
  .prec (aggInitR 2 .maximum) (aggStepR (program ["i", "a", "b"] quoBody) .maximum)

theorem vec3_cases (a b c : PTm k) : (![a, b, c] : Fin 3 → PTm k) = Fin.cases a ![b, c] := by
  funext i; fin_cases i <;> rfl

theorem subst_vec3 {m : Nat} (σ : Fin k → PTm m) (f : PR 3) (a b c : PTm k) :
    Syn.subst σ (app f ![a, b, c]) = app f ![Syn.subst σ a, Syn.subst σ b, Syn.subst σ c] := by
  rw [ConciseIPRA.PTm.subst_app]; congr 1; funext i; fin_cases i <;> rfl

theorem aggAt_quo (j a b : PTm k) : aggAt .maximum quoBody j ![a, b] = app quoAgg ![j, a, b] := by
  rw [vec3_cases]; rfl

theorem quoAgg_zero (a b : PTm k) : Γ ⊢[PRAAx] app quoAgg ![zero, a, b] ≐ zero := by
  simpa only [aggAt_quo] using agg_zero_maximum (Γ := Γ) quoBody ![a, b]

theorem readQuoBody (j a b : PTm k) :
    Γ ⊢[PRAAx] bodyAt quoBody j ![a, b] ≐ j * leBit (j * b) a :=
  readMul (readVar _ _) (readLeB (readMul (readVar _ _) (readVar _ _)) (readVar _ _))

theorem quoAgg_succ (j a b : PTm k) :
    Γ ⊢[PRAAx] app quoAgg ![succ j, a, b] ≐
      app quoAgg ![j, a, b] + monus (j * leBit (j * b) a) (app quoAgg ![j, a, b]) := by
  have h := agg_max_succ (Γ := Γ) quoBody j ![a, b]; rw [aggAt_quo, aggAt_quo] at h
  exact h.eqTrans (congrAdd (.eqRefl _) (congrMonus (readQuoBody j a b) (.eqRefl _)))

theorem readQuotient (a b : PTm k) :
    Γ ⊢[PRAAx] ap2 quotientR a b ≐
      sg b * app quoAgg ![succ a, a, b] + monus (succ zero) b * num 0 := by
  have h : Γ ⊢[PRAAx] app quotientR ![a, b] ≐ sg b * aggAt .maximum quoBody (a + num 1) ![a, b] + monus (succ zero) b * num 0 :=
    readIte (readVar _ _) (readAgg .maximum "i" quoBody (readAdd (readVar _ _) (readNum _ _))) (readNum 0 _)
  rw [aggAt_quo] at h
  exact h.eqTrans (congrAdd (congrMul (.eqRefl _) (congrApp quoAgg (Fin.cases (succ_eq_add_one a).eqSymm fun _ => .eqRefl _))) (.eqRefl _))

/-! ## The invariant -/

/-- Variables: `0 = j` with `J = j + 1`, `1 = a`, `2 = c` with divisor `B = c + 1`. -/
abbrev quoB : PTm 3 := succ (var 2)
abbrev quoQ : PTm 3 := app quoAgg ![succ (var 0), var 1, quoB]

/-- `Q·B ≤ a`, `Q < J`, and `J ≤ Q + 1` or `a < (Q + 1)·B`. -/
abbrev quoInv : Fm PTm 3 :=
  le (quoQ * quoB) (var 1) ⋏
    (lt quoQ (succ (var 0)) ⋏ (le (succ (var 0)) (succ quoQ) ⋎ lt (var 1) (succ quoQ * quoB)))

private theorem quoInv₀ : ([] : List (Fm PTm 3)) ⊢[PRAAx] quoInv := by
  simpa only [maxThresholdSpec, ← vec2_cases, aggAt_quo, quoInv, quoQ] using!
    agg_max_threshold (Γ := []) quoBody ![var 1, quoB] Sym.mul ![quoB] (var 1) (var 0)
      (by rw [← vec2_cases]; exact le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _))
      ((readQuoBody zero (var 1) quoB).eqTrans (zero_mul _))
      (by
        have hp : (fun i : Fin 1 => Syn.shift (![quoB] i)) = ![Syn.shift quoB] := by funext i; fin_cases i; rfl
        have hw : (fun i : Fin 2 => Syn.shift (![var 1, quoB] i)) = ![Syn.shift (var 1), Syn.shift quoB] := by funext i; fin_cases i <;> rfl
        simpa only [List.map_nil, ← congrArg (bodyAt quoBody (succ (var 0))) hw, hp, ← vec2_cases] using!
          readQuoBody (Γ := []) (succ (var 0)) (Syn.shift (var 1)) (Syn.shift quoB))

/-! ## The quotient and the remainder -/

/-- At a divisor `c + 1`: `Q·(c+1) ≤ a < (Q+1)·(c+1)` for `Q = quoAgg(a + 1, a, c + 1)`. -/
theorem quoAgg_spec (a c : PTm k) :
    Γ ⊢[PRAAx] le (app quoAgg ![succ a, a, succ c] * succ c) a ⋏
      lt a (succ (app quoAgg ![succ a, a, succ c]) * succ c) := by
  have h := inst (Γ := Γ) quoInv₀ ![a, a, c]
  simp only [quoInv, quoQ, quoB, Fm.subst_and, Fm.subst_or, subst_le, subst_lt, subst_vec3,
    ConciseIPRA.PTm.subst_succ, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact .andI (.andE₁ h) (.orE (.andE₂ (.andE₂ h))
    (lt_of_lt_of_le Prf.hyp0 (by ipra_le 𝔞 (succ (app quoAgg ![succ a, a, succ c])) * 𝔞 c)) Prf.hyp0)

/-- The compiled quotient is the library's `quo` at every positive divisor. -/
theorem quotient_eq (a c : PTm k) : Γ ⊢[PRAAx] ap2 quotientR a (succ c) ≐ quo a (succ c) :=
  let sp := quoAgg_spec (Γ := Γ) a c
  (readQuotient a (succ c)).eqTrans ((ite_of_succ (.eqRefl _)).eqTrans
    (le_antisymm (Division.le_quo_of_mul_le (.eqRefl (succ c)) (le_congr (mul_comm _ _) (.eqRefl _) (.andE₁ sp)))
      (Order.le_of_lt_succ (Division.quo_lt_of_lt_mul (.eqRefl (succ c)) (lt_congr (.eqRefl _) (mul_comm _ _) (.andE₂ sp))))))

/-- Division by zero gives zero. -/
theorem quotient_zero (a : PTm k) : Γ ⊢[PRAAx] ap2 quotientR a zero ≐ zero :=
  (readQuotient a zero).eqTrans (ite_of_zero (.eqRefl _))

/-- The quotient comparison with a divisor known to be positive. -/
theorem quotient_eq_at (a : PTm k) {b c : PTm k} (hb : Γ ⊢[PRAAx] b ≐ succ c) :
    Γ ⊢[PRAAx] ap2 quotientR a b ≐ quo a b :=
  (congrAp2 quotientR (.eqRefl _) hb).eqTrans
    ((quotient_eq a c).eqTrans (congrAp2 quoF (.eqRefl _) hb.eqSymm))

/-- The packet remainder agrees with the library remainder at a positive divisor. -/
theorem mod_eq_at (a : PTm k) {b c : PTm k} (hb : Γ ⊢[PRAAx] b ≐ succ c) :
    Γ ⊢[PRAAx] monus a (ap2 quotientR a b * b) ≐ rem a b :=
  (congrMonus ((Prf.andE₁ (div_mod_at (x := a) hb)).eqTrans ((add_comm _ _).eqTrans
    (congrAdd (.eqRefl _) ((mul_comm _ _).eqTrans (congrMul (quotient_eq_at a hb).eqSymm (.eqRefl _)))))) (.eqRefl _)).eqTrans (add_monus _ _)

/-- `a ∸ quo a B · B` is the library's remainder. -/
theorem mod_eq (a c : PTm k) :
    Γ ⊢[PRAAx] monus a (ap2 quotientR a (succ c) * succ c) ≐ rem a (succ c) :=
  mod_eq_at a (.eqRefl (succ c))

/-! ## Readers for `divE` and `modE` -/

theorem readDivE {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (divE a b) w (ap2 quotientR x y) :=
  readCall2 quotientR ha hb

theorem readModE {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (modE a b) w (monus x (ap2 quotientR x y * y)) :=
  readSub ha (readMul (readDivE ha hb) hb)

/-! ## The packet's remainder -/

/-- `modE x y` as the packet computes it: `x ∸ quotientR(x, y)·y`. -/
abbrev pmod (x y : PTm k) : PTm k := monus x (ap2 quotientR x y * y)

theorem pmod_congr {x x' y y' : PTm k} (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] pmod x y ≐ pmod x' y' :=
  congrMonus hx (congrMul (congrAp2 quotientR hx hy) hy)

theorem pmod_of_zero {x y : PTm k} (hx : Γ ⊢[PRAAx] x ≐ zero) : Γ ⊢[PRAAx] pmod x y ≐ zero :=
  (congrMonus hx (.eqRefl _)).eqTrans (zero_monus _)

theorem pquo_zero_left (b : PTm k) : Γ ⊢[PRAAx] ap2 quotientR zero b ≐ zero :=
  .orE (zero_or_succ b) ((congrAp2 quotientR (.eqRefl _) Prf.hyp0).eqTrans (quotient_zero zero))
    ((quotient_eq_at zero Prf.hyp0).eqTrans (quo_zero _))

theorem pmod_of_lt {x y : PTm k} (hy : Γ ⊢[PRAAx] le (succ zero) y) (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] pmod x y ≐ x :=
  (mod_eq_at x (Common.pos_of_one_le hy)).eqTrans
    (Prf.andE₂ (Division.div_mod_of_lt (Common.pos_of_one_le hy) h))

theorem pquo_of_lt {x y : PTm k} (hy : Γ ⊢[PRAAx] le (succ zero) y) (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] ap2 quotientR x y ≐ zero :=
  (quotient_eq_at x (Common.pos_of_one_le hy)).eqTrans
    (Prf.andE₁ (Division.div_mod_of_lt (Common.pos_of_one_le hy) h))

/-- Dividing a positive term by itself gives quotient one and remainder zero. -/
private theorem div_mod_self_at {y : PTm k} (hy : Γ ⊢[PRAAx] le (succ zero) y) :
    Γ ⊢[PRAAx] (quo y y ≐ succ zero) ⋏ (rem y y ≐ zero) :=
  div_mod_unique_at (Common.pos_of_one_le hy)
    ((congrAdd (Common.mul_one_right y) (.eqRefl _)).eqTrans (add_zero y)).eqSymm hy

theorem pmod_self {y : PTm k} (hy : Γ ⊢[PRAAx] le (succ zero) y) : Γ ⊢[PRAAx] pmod y y ≐ zero :=
  (mod_eq_at y (Common.pos_of_one_le hy)).eqTrans (Prf.andE₂ (div_mod_self_at hy))

theorem pquo_one_one : Γ ⊢[PRAAx] ap2 quotientR (succ zero : PTm k) (succ zero) ≐ succ zero :=
  (quotient_eq (succ zero) zero).eqTrans (Prf.andE₁ (div_mod_self_at (le_refl _)))

/-- `digitE word base index` reads as `pmod(quotientR(word, base^index), base)`. -/
theorem readDigit {a b c : E ctx} {w} {x y z : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) (hc : Reads (Γ := Γ) c w z) :
    Reads (Γ := Γ) (digitE a b c) w (pmod (ap2 quotientR x (pw y z)) y) :=
  readModE (readDivE ha (readPow hb hc)) hb

/-! ## The packet remainder is below the modulus and is the library's -/

theorem pmod_eq_rem (x p : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] pmod x p ≐ rem x p :=
  mod_eq_at x (Common.pos_of_one_le hp)

export LeanProofs.IPRA.Foundations.DivisionBounds (rem_lt)

theorem pmod_lt (x p : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) : Γ ⊢[PRAAx] lt (pmod x p) p :=
  lt_congr (pmod_eq_rem x p hp).eqSymm (.eqRefl _) (rem_lt x p hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
