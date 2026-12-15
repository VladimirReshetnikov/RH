import IPRADerivations.Algebra.FiniteSeries.QuadraticSeparation
import IPRADerivations.Algebra.FiniteSeries.QuadraticNormSeed
import IPRADerivations.Algebra.FiniteFields.QuadraticNormInverse

/-! A single bounded search supplies the positive coordinates of a linear
form, its inverse norm, and both residue tests for the lifted form. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra exports
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteFields.Quadratic (field primitive_parameters)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open WordField (maximal)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {p c k F R S B : PTm n}

theorem quadratic_eval_speed (p x : PTm n) {q : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B) :
    Γ ⊢[PRAAx] quadraticEval q F R S p B x ≐ mixedSpeed q F R S (rem x p) (coef p x one) B := by
  unfold quadraticEval twoDigit mixedSpeed coeffScalar
  ipra_rw [FiniteFields.constant_digit hp,coeff_scalar_left _ _ _ _ _ _ _ hq,hb]
    using [subst_coeffAdd,subst_coeffScale,subst_coeffMul]

variable [ModularCoefficients] [CoordinateCoefficients]

theorem quadratic_seeds (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (h : Γ ⊢[PRAAx] noRoot p c)
    (hb : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (sq : let q := pw p k
          Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c)) :
    let q := pw p k
    let G := maximal p two (rem c p)
    let x := rem G p
    let y := coef p G one
    let N := mixedNorm c x y
    let a := primePowerInverse p one N
    let Z := mixedSpeed q F R S x y B
    Γ ⊢[PRAAx] le one x ⋏ le one y ⋏ neg (dvd p a) ⋏ rem (a*N) p ≐ one ⋏
      inverseNormResidue p k F R S Z a (inverseNormError p k F R S Z a) ⋏
      primitiveResidue p k F R S (coeffLift p k F R S Z) (pred (pw p two)) := by
  have v := field hp h
  have data := primitive_parameters hp h
  have gen := data.andE₁
  have unit := data.andE₂.andE₂.andE₂
  have order := quadratic_primitive hk hF hR v hb sq gen
  have lift := coeff_lift_primitive _ _ _ _ _ _ _ hp hk hF hR order
  have norm := quadratic_inverse_norm hk hF hR v hb sq gen unit.andE₂
  have low := WordField.pos v
  have e := quadratic_eval_speed p (maximal p two (rem c p)) low (le_trans low (le_base_pw hk)) hb
  ipra_rw [e] at lift using [subst_primitiveResidue,subst_coeffLift]
  ipra_rw [e] at norm using [subst_inverseNormResidue,subst_inverseNormError]
  exact .andI data.andE₂.andE₁ (.andI data.andE₂.andE₂.andE₁
    (.andI unit.andE₁ (.andI unit.andE₂ (.andI norm lift))))

#print axioms quadratic_eval_speed
#print axioms quadratic_seeds

end LeanProofs.IPRA.Algebra.FiniteSeries
