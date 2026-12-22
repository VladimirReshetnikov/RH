import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiSquarefreePeel
import IPRADerivations.Core.RewriteTactics

/-!
# Complete sums of the Jacobi character

The Legendre mean-zero law passes through a coprime factor by CRT. An
odd squarefree modulus greater than one has such a factor at its least
prime, so the literal positive and negative Jacobi sums are equal.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiMeanZero

open_ipra
open JacobiCharacter (positive negative)
open JacobiSquarefreePeel (squarefree cofactor peel)
open Primes (lpf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positive Jacobi part with the modulus as the packed sum parameter. -/
abbrev positiveBody : PTm 2 := positive (var 1) (var 0)

/-- Negative Jacobi part with the modulus as the packed sum parameter. -/
abbrev negativeBody : PTm 2 := negative (var 1) (var 0)

@[simp] theorem positive_at (m i : PTm n) : inst2 positiveBody i m = positive m i := by
  simp [positiveBody, inst2]

@[simp] theorem negative_at (m i : PTm n) : inst2 negativeBody i m = negative m i := by
  simp [negativeBody, inst2]

/-- Equality of the two complete Jacobi sums at a modulus. -/
abbrev meanZero (m : PTm n) : Fm PTm n :=
  ap2 (sumF positiveBody) m m ≐ ap2 (sumF negativeBody) m m

/-- The prime case reads back the existing quadratic-character orthogonality proof. -/
theorem prime_mean_zero (p : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) : Γ ⊢[PRAAx] meanZero p := by
  have pos : Γ ⊢[PRAAx] ap2 (sumF positiveBody) p p ≐ ap2 (sumF quadP) p p := by
    refine sum_congr_bounded positiveBody quadP p p p ?_
    ipra_enter [_hi] with [hp]
    exact (JacobiCharacter.prime_parts (Syn.shift p) (var 0) hp).andE₁
  have neg : Γ ⊢[PRAAx] ap2 (sumF negativeBody) p p ≐ ap2 (sumF quadM) p p := by
    refine sum_congr_bounded negativeBody quadM p p p ?_
    ipra_enter [_hi] with [hp]
    exact (JacobiCharacter.prime_parts (Syn.shift p) (var 0) hp).andE₂
  exact pos.eqTrans ((quad_orth hp odd).eqTrans neg.eqSymm)

private abbrev crtPositive := JacobiCrtCorrelation.positiveBody positiveBody negativeBody positiveBody negativeBody
private abbrev crtNegative := JacobiCrtCorrelation.negativeBody positiveBody negativeBody positiveBody negativeBody
private abbrev crtData (p q : PTm n) := pairT (pairT p q) (pairT p q)

private theorem crt_parts (p q i : PTm n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] (inst2 positiveBody i (p*q) ≐ inst2 crtPositive i (crtData p q)) ⋏
      (inst2 negativeBody i (p*q) ≐ inst2 crtNegative i (crtData p q)) := by
  have product := JacobiCharacter.denominator_product p q i hp hq
  have atP := JacobiCharacter.remainder_parts p i hp
  have atQ := JacobiCharacter.remainder_parts q i hq
  have reads (f g : PTm 2) := CrtProductSum.product_body_at (Γ := Γ) f g i p q p q
  have pp := reads positiveBody positiveBody
  have nn := reads negativeBody negativeBody
  have pn := reads positiveBody negativeBody
  have np := reads negativeBody positiveBody
  unfold crtPositive crtNegative JacobiCrtCorrelation.positiveBody JacobiCrtCorrelation.negativeBody
  simp only [inst2_addBody, positive_at, negative_at] at pp nn pn np ⊢
  exact .andI (product.andE₁.eqTrans
      ((congrAdd (congrMul atP.andE₁.eqSymm atQ.andE₁.eqSymm)
        (congrMul atP.andE₂.eqSymm atQ.andE₂.eqSymm)).eqTrans (congrAdd pp nn).eqSymm))
    (product.andE₂.eqTrans
      ((congrAdd (congrMul atP.andE₁.eqSymm atQ.andE₂.eqSymm)
        (congrMul atP.andE₂.eqSymm atQ.andE₁.eqSymm)).eqTrans (congrAdd pn np).eqSymm))

/-- Appending any coprime positive modulus preserves the zero complete sum. -/
theorem mean_zero_coprime (p q : PTm n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (coprime : Γ ⊢[PRAAx] gcd p q ≐ one) (mean : Γ ⊢[PRAAx] meanZero p) :
    Γ ⊢[PRAAx] meanZero (p*q) := by
  have pos : Γ ⊢[PRAAx] ap2 (sumF positiveBody) (p*q) (p*q) ≐ ap2 (sumF crtPositive) (p*q) (crtData p q) := by
    refine sum_congr_bounded positiveBody crtPositive (p*q) (crtData p q) (p*q) ?_
    ipra_enter [_hi] with [hp, hq] using [crtData]
    simpa only [positive_at, negative_at, Syn.shift, crtData] using (crt_parts (Syn.shift p) (Syn.shift q) (var 0) hp hq).andE₁
  have neg : Γ ⊢[PRAAx] ap2 (sumF negativeBody) (p*q) (p*q) ≐ ap2 (sumF crtNegative) (p*q) (crtData p q) := by
    refine sum_congr_bounded negativeBody crtNegative (p*q) (crtData p q) (p*q) ?_
    ipra_enter [_hi] with [hp, hq] using [crtData]
    simpa only [positive_at, negative_at, Syn.shift, crtData] using (crt_parts (Syn.shift p) (Syn.shift q) (var 0) hp hq).andE₂
  have left : Γ ⊢[PRAAx] ap2 (sumF positiveBody) p p+zero ≐ ap2 (sumF negativeBody) p p+zero :=
    congrAdd mean (.eqRefl zero)
  have mass := JacobiCrtCorrelation.signed_sum_product positiveBody negativeBody positiveBody negativeBody
    p q p q zero zero (ap2 (sumF negativeBody) q q) (ap2 (sumF positiveBody) q q)
    hp hq coprime left (add_comm _ _)
  ipra_rw* [zero_mul _, add_zero _] at mass
  exact pos.eqTrans (mass.eqTrans neg.eqSymm)

/-- The literal Jacobi character of an odd squarefree modulus greater than one has mean zero. -/
theorem squarefree_mean_zero (m : PTm n) (hm2 : Γ ⊢[PRAAx] le two m)
    (odd : Γ ⊢[PRAAx] par m ≐ one) (free : Γ ⊢[PRAAx] squarefree m) :
    Γ ⊢[PRAAx] meanZero m := by
  have factor := peel m hm2 odd free
  unfold meanZero
  ipra_rw [factor.factor]
  exact mean_zero_coprime (lpf m) (cofactor m) (Common.pos_of_two_le factor.prime.andE₁)
    factor.cofactorPositive factor.coprime (prime_mean_zero (lpf m) factor.prime factor.primeOdd)

#print axioms prime_mean_zero
#print axioms mean_zero_coprime
#print axioms squarefree_mean_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiMeanZero
