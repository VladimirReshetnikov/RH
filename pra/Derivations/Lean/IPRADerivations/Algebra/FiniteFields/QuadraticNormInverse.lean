import IPRADerivations.Algebra.FiniteFields.QuadraticNormOrder
import IPRADerivations.Algebra.FiniteFields.ScalarOrder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! Positive digit choices and a unit inverse for a rootless quadratic form. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Algebra.FiniteFields.Quadratic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.PolynomialWords
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c g : PTm n}

theorem norm_inverse (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hg : Γ ⊢[PRAAx] generator p two (rem c p) g) :
    let x := rem g p
    let y := coef p g one
    let N := x*x + c*(y*y)
    let a := primePowerInverse p one N
    Γ ⊢[PRAAx] neg (dvd p a) ⋏ rem (a * N) p ≐ one := by
  let N := rem g p * rem g p + c*(coef p g one * coef p g one)
  have nz : Γ ⊢[PRAAx] neg (rem N p ≐ zero) := by
    have e := (primitive_norm h hg).andE₁
    ipra_enter [z] with [e] using [neg]
    exact lt_irrefl zero _ (le_congr (.eqRefl one) z e)
  have inv := prime_power_inverse p one N hp (le_refl _) nz
  ipra_rw [pw_one_eq] at inv
  refine .andI ?_ inv
  have r := Common.pos_of_one_le (pos h)
  ipra_enter [bad] with [r,inv] using [neg]
  have z := dvd_mul' r N bad
  exact lt_irrefl zero _ (le_congr (.eqRefl one) (inv.eqSymm.eqTrans z) (le_refl _))

/-- The generator and its inverse norm are bounded programs in p and c. -/
theorem primitive_parameters (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (h : Γ ⊢[PRAAx] noRoot p c) :
    let H := rem c p
    let G := maximal p two H
    let x := rem G p
    let y := coef p G one
    let N := x*x + c*(y*y)
    let a := primePowerInverse p one N
    Γ ⊢[PRAAx] generator p two H G ⋏ le one x ⋏ le one y ⋏
      neg (dvd p a) ⋏ rem (a * N) p ≐ one := by
  have z := primitive_word hp h
  exact .andI z.andE₁ (.andI z.andE₂.andE₁ (.andI z.andE₂.andE₂
    (norm_inverse hp (field hp h) z.andE₁)))

/-- The scalar order test accepts every inverse of the generator norm. -/
theorem primitive_inverse {a : PTm n} (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hg : Γ ⊢[PRAAx] generator p two (rem c p) g)
    (inv : let x := rem g p
           let y := coef p g one
           Γ ⊢[PRAAx] rem (a * (x*x + c*(y*y))) p ≐ one) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred p)) ⟶ neg (var 0 ≐ zero) ⟶
      neg (rem (pw (Syn.shift a) (var 0)) (Syn.shift p) ≐ one)) :=
  inverse_order_test h ((primitive_norm h hg).andE₂.eqTrans (prime_size h)) inv

#print axioms primitive_inverse
#print axioms norm_inverse
#print axioms primitive_parameters

end LeanProofs.IPRA.Algebra.FiniteFields.Quadratic
