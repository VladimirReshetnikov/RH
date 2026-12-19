import IPRADerivations.Foundations.StandardModel.StandardArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticTail
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Complex.Basic

/-!
# The standard-model Dirichlet character of the compiled quartic table

The residue coefficients are the values of the four original primitive-
recursive class bodies. Their checked multiplication rules give the real
and imaginary parts of the product, and their checked bound gives the five
possible Gaussian values. This constructs a Mathlib Dirichlet character
with those literal standard-model values.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticCharacterReading

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The natural evaluation of an original class body at a residue and quarter-period parameter. -/
def coefficient (C : PTm 2) (x m : Nat) : Nat := termValue C ![x, m]

/-- The real and imaginary signed values of the four compiled coefficients. -/
def residueValue (m x : Nat) : ℂ :=
  ⟨(coefficient quartC0 x m : ℝ) - (coefficient quartC2 x m : ℝ),
    (coefficient quartC1 x m : ℝ) - (coefficient quartC3 x m : ℝ)⟩

theorem eval_qchP (m : PTm k) (e : Fin k → Nat) :
    termValue (qchP m) e = 4 * termValue m e + 1 := by
  rw [qchP, eval_succ, eval_mul, eval_mul, eval_two, ← Nat.mul_assoc]

private theorem prime_context (M : PTm k) (e : Fin k → Nat)
    (hp : Nat.Prime (4 * termValue M e + 1)) : naturalTerms.Holds (Primes.prime (qchP M)) e :=
  holds_prime_of_prime _ _ (by simpa only [eval_qchP] using hp)

/-- Read the precise four signed components at a product of standard residues. -/
theorem residue_mul {m : Nat} (hp : Nat.Prime (4*m+1)) (x y : Nat) :
    residueValue m ((x * y) % (4*m+1)) = residueValue m x * residueValue m y := by
  let M : PTm 3 := var 2; let P := qchP M; let X : PTm 3 := var 0; let Y : PTm 3 := var 1
  let e : Fin 3 → Nat := ![x, y, m]
  have hv := prime_context M e hp
  have red : termValue (rem (X*Y) P) e = (x*y) % (4*m+1) := by
    rw [eval_rem _ _ _ (by rw [eval_qchP]; positivity), eval_mul, eval_qchP]; rfl
  have h0 := eval_eq_single e hv (qch_mul_at0 (x := X) (y := Y) Prf.hyp0 (.eqRefl P))
  have h1 := eval_eq_single e hv (qch_mul_at1 (x := X) (y := Y) Prf.hyp0 (.eqRefl P))
  have h2 := eval_eq_single e hv (qch_mul_at2 (x := X) (y := Y) Prf.hyp0 (.eqRefl P))
  have h3 := eval_eq_single e hv (qch_mul_at3 (x := X) (y := Y) Prf.hyp0 (.eqRefl P))
  simp only [eval_add, eval_mul, eval_inst2, red, show termValue M e = m from rfl,
    show termValue X e = x from rfl, show termValue Y e = y from rfl] at h0 h1 h2 h3
  apply Complex.ext <;> simp only [residueValue, coefficient, Complex.mul_re, Complex.mul_im] <;>
    (first | rw [h0, h2] | rw [h1, h3]) <;> push_cast <;> ring

private theorem residue_one {m : Nat} (hp : Nat.Prime (4*m+1)) : residueValue m 1 = 1 := by
  let M : PTm 1 := var 0; let e : Fin 1 → Nat := fun _ => m
  have hv := prime_context M e hp
  have red : termValue (rem (succ zero) (qchP M)) e = 1 := by
    rw [eval_rem _ _ _ (by rw [eval_qchP]; positivity), eval_succ, eval_zero, eval_qchP]
    exact Nat.mod_eq_of_lt hp.one_lt
  have h0 := eval_eq_single e hv (quart_one0 Prf.hyp0 (.eqRefl (qchP M)))
  have h1 := eval_eq_single e hv (quart_one1 Prf.hyp0 (.eqRefl (qchP M)))
  have h2 := eval_eq_single e hv (quart_one2 Prf.hyp0 (.eqRefl (qchP M)))
  have h3 := eval_eq_single e hv (quart_one3 Prf.hyp0 (.eqRefl (qchP M)))
  simp only [eval_inst2, red, eval_succ, eval_zero, show termValue M e = m from rfl] at h0 h1 h2 h3
  apply Complex.ext <;> simp only [residueValue, coefficient, Complex.one_re, Complex.one_im] <;>
    (first | rw [h0, h2] | rw [h1, h3]) <;> norm_num

private theorem qch_unit_zero (M : PTm k) (h : Γ ⊢[PRAAx] Primes.prime (qchP M)) :
    Γ ⊢[PRAAx] qchU M zero ≐ zero :=
  eqb_of_ne (.impI (le_lt_absurd _ h.andE₁.wk
    (lt_congr (DiophantineNumberTheory.Coprime.eq_one_of_dvd_one (Common.succ_pos _)
      (dvd_congr Prf.hyp0 (gcd_greatest_at (dvd_zero _) (dvd_self _)).wk)).eqSymm (.eqRefl _) (le_refl two))))

private theorem quartic_zero (j : Fin 4) (M : PTm k) (h : Γ ⊢[PRAAx] Primes.prime (qchP M)) :
    Γ ⊢[PRAAx] inst2 (quarticClass j) zero M ≐ zero := by
  have hu := qch_unit_zero M h
  fin_cases j <;> dsimp [quarticClass] <;>
    (first | rw [inst2_quartC0] | rw [inst2_quartC1] | rw [inst2_quartC2] | rw [inst2_quartC3]) <;>
    exact mul_eq_zero_of_left hu

private theorem residue_zero {m : Nat} (hp : Nat.Prime (4*m+1)) : residueValue m 0 = 0 := by
  let M : PTm 1 := var 0; let e : Fin 1 → Nat := fun _ => m
  have hj (j : Fin 4) : coefficient (quarticClass j) 0 m = 0 := by
    simpa only [coefficient, eval_inst2, eval_zero, show termValue M e = m from rfl] using
      eval_eq_single e (prime_context M e hp) (quartic_zero j M Prf.hyp0)
  apply Complex.ext
  · simp only [residueValue, Complex.zero_re]
    rw [show coefficient quartC0 0 m = 0 from hj 0, show coefficient quartC2 0 m = 0 from hj 2]; norm_num
  · simp only [residueValue, Complex.zero_im]
    rw [show coefficient quartC1 0 m = 0 from hj 1, show coefficient quartC3 0 m = 0 from hj 3]; norm_num

/-- The Mathlib Dirichlet character with the literal values of the compiled quartic table. -/
def character (m : Nat) (hp : Nat.Prime (4*m+1)) : DirichletCharacter ℂ (4*m+1) where
  toFun x := residueValue m x.val
  map_one' := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]
    exact residue_one hp
  map_mul' x y := by
    rw [ZMod.val_mul]
    exact residue_mul hp x.val y.val
  map_nonunit' x h := by
    letI : Fact (Nat.Prime (4*m+1)) := ⟨hp⟩
    have e : x = 0 := by
      by_contra hx
      exact h (isUnit_iff_ne_zero.2 hx)
    rw [e, ZMod.val_zero]
    exact residue_zero hp

/-- Exact evaluation on a positive or zero integer input, with the same residue reduction as the table. -/
theorem character_natCast {m : Nat} (hp : Nat.Prime (4*m+1)) (x : Nat) :
    character m hp (x : ZMod (4*m+1)) = residueValue m (x % (4*m+1)) := by
  change residueValue m (x : ZMod (4*m+1)).val = _
  rw [ZMod.val_natCast]

private theorem coefficient_mass {m : Nat} (hp : Nat.Prime (4*m+1)) (x : Nat) :
    coefficient quartC0 x m + coefficient quartC1 x m + coefficient quartC2 x m + coefficient quartC3 x m ≤ 1 := by
  let M : PTm 2 := var 1; let X : PTm 2 := var 0; let e : Fin 2 → Nat := ![x, m]
  simpa only [coefficient, eval_add, eval_inst2, show termValue X e = x from rfl,
    show termValue M e = m from rfl, eval_succ, eval_zero] using
    (holds_le _ _ e).1 (naturalTerms_sound (qch_bound_at (c := X) (Prf.hyp0 : [Primes.prime (qchP M)] ⊢[PRAAx] _)) e
      (by simpa using prime_context M e hp))

/-- Every standard value of the literal character is zero or a fourth root of unity. -/
theorem character_values {m : Nat} (hp : Nat.Prime (4*m+1)) (x : ZMod (4*m+1)) :
    let z := character m hp x
    z = 0 ∨ z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I := by
  let a := coefficient quartC0 x.val m; let b := coefficient quartC1 x.val m
  let c := coefficient quartC2 x.val m; let d := coefficient quartC3 x.val m
  have h : a + b + c + d ≤ 1 := coefficient_mass hp x.val
  have hcases : (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=0 ∧ b=1 ∧ c=0 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ c=1 ∧ d=0) ∨ (a=0 ∧ b=0 ∧ c=0 ∧ d=1) := by omega
  let z : ℂ := ⟨(a : ℝ) - c, (b : ℝ) - d⟩
  change z = 0 ∨ z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I; dsimp only [z]
  rcases hcases with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ |
    ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ <;>
    rw [ha, hb, hc, hd] <;> norm_num [Complex.ext_iff]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticCharacterReading
