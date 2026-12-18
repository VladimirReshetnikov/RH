import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDifference
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicDivisor

/-! # Cyclic divisors from divisibility in the monic algebra

For the residue g giving the cyclic operator and r giving a local
factor, it suffices to divide p (1 − g)^(2 e T) by r^(i T) in the
monic quotient. The scalar p contributes precisely p^m to the norm.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMonicCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalArgmin (rationalEq)
open RationalCyclicAction (difference divisor)
open RationalDeterminantPrimeIntegral renaming integral → atPrime
open RationalIntegralCompanion (rows)
open RationalMonicDivisibility (quotient of_remainder of_quotient)
open RationalMonicIteration (iterate shape valuations invariant)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (nonzero value ratio congr_value value_ratio value_power value_multiply)
open RationalPrimeValuationOrder (integral_divide_of_le)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F G R Q m x T e i : PTm n}

def dividend (p F G m T e : PTm n) :=
  iterate F (oneMinus F G m) m (ratio p one zero) (T*two*e)

def factorPower (p F R m T i : PTm n) :=
  iterate F R m (ratio p zero zero) (T*i)

private theorem divide {U A B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference U m) m))
    (a : Γ ⊢[PRAAx] ZT.eq (value p A)
      (ZT.ofNat m*ZT.ofNat one+ZT.ofNat (T*two*e)*value p (determinant (difference U m) m)))
    (b : Γ ⊢[PRAAx] ZT.eq (value p B) (ZT.ofNat m*ZT.ofNat zero+ZT.ofNat (T*i)*value p x))
    (h : Γ ⊢[PRAAx] zle (value p B) (value p A)) :
    Γ ⊢[PRAAx] atPrime p (divisor p U m x T e i) := by
  have c := value_ratio p m zero hp
  have d := value_power p _ (T*two*e) hp free
  have f := value_multiply _ _ _ hp c.andE₁ d.andE₁
  have g := value_power p x (T*i) hp hx
  have unit : Γ ⊢[PRAAx] ZT.eq (value p (ratio p m zero)) (ZT.ofNat m) := c.andE₂
  have cmp : Γ ⊢[PRAAx] zle (value p (RationalScalarPowerGaussianEmbedding.power x (T*i)))
      (value p (RationalArithmetic.multiply (ratio p m zero)
        (RationalScalarPowerGaussianEmbedding.power (determinant (difference U m) m) (T*two*e)))) := by
    ipra_zle [one] zsl h with ZT.toZ_eq f.andE₂ + ZT.toZ_eq unit + ZT.toZ_eq d.andE₂ -
      ZT.toZ_eq g.andE₂ - ZT.toZ_eq a + ZT.toZ_eq b
  unfold divisor
  exact integral_divide_of_le hp g.andE₁ (.impI cmp.wk)

private theorem norm_comparison
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] rowShape R m zero)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (multiplicationMatrix F G m) m) m))
    (hx : Γ ⊢[PRAAx] nonzero x) (eq : Γ ⊢[PRAAx] rationalEq (norm F R m) x)
    (test : (Γ ⊢[PRAAx] nonzero (norm F (dividend p F G m T e) m)) →
      (Γ ⊢[PRAAx] nonzero (norm F (factorPower p F R m T i) m)) →
      (Γ ⊢[PRAAx] zle (value p (norm F (factorPower p F R m T i) m))
        (value p (norm F (dividend p F G m T e) m)))) :
    Γ ⊢[PRAAx] atPrime p (divisor p (multiplicationMatrix F G m) m x T e i) := by
  let U := multiplicationMatrix F G m
  let A := norm F (dividend p F G m T e) m
  let B := norm F (factorPower p F R m T i) m
  have g := congr_value p _ _ hp free (difference_norm hm hf hg)
  have r := congr_value p _ _ hp hx eq
  have a := valuations p F (oneMinus F G m) m one zero (T*two*e) hp hm len hf
    (oneMinus_shape F G m) g.andE₁
  have b := valuations p F R m zero zero (T*i) hp hm len hf hr r.andE₁
  refine divide (A := A) (B := B) (U := U) (m := m) (T := T) (e := e) (i := i)
    hp hx free ?_ ?_ (test a.andE₁ b.andE₁)
  · apply ZT.derive
    simp only [A,dividend,U,ZT.toZ_eq a.andE₂,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq g.andE₂]
    rfl
  · apply ZT.derive
    simp only [B,factorPower,ZT.toZ_eq b.andE₂,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq r.andE₂]
    rfl

theorem divisor_of_remainder
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] rowShape R m zero) (hq : Γ ⊢[PRAAx] rowShape Q m zero)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (multiplicationMatrix F G m) m) m))
    (hx : Γ ⊢[PRAAx] nonzero x) (eq : Γ ⊢[PRAAx] rationalEq (norm F R m) x)
    (f : Γ ⊢[PRAAx] rows p F m) (q : Γ ⊢[PRAAx] rows p Q m)
    (id : Γ ⊢[PRAAx] scalarRows (dividend p F G m T e) m ≐
      scalarRows (productRemainder F (factorPower p F R m T i) Q m) m) :
    Γ ⊢[PRAAx] atPrime p (divisor p (multiplicationMatrix F G m) m x T e i) := by
  refine norm_comparison hp hm len hf hg hr free hx eq ?_
  intro a _
  exact of_remainder (A := dividend p F G m T e) (B := factorPower p F R m T i)
    hp hm len hf (shape _ _ _ _ _) (shape _ _ _ _ _) hq f q a id

theorem divisor_of_quotient
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] rowShape R m zero)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (multiplicationMatrix F G m) m) m))
    (hx : Γ ⊢[PRAAx] nonzero x) (eq : Γ ⊢[PRAAx] rationalEq (norm F R m) x)
    (f : Γ ⊢[PRAAx] rows p F m)
    (q : Γ ⊢[PRAAx] rows p (quotient F (dividend p F G m T e) (factorPower p F R m T i) m) m) :
    Γ ⊢[PRAAx] atPrime p (divisor p (multiplicationMatrix F G m) m x T e i) := by
  refine norm_comparison hp hm len hf hg hr free hx eq ?_
  intro a b
  exact of_quotient (A := dividend p F G m T e) (B := factorPower p F R m T i)
    hp hm len hf (shape _ _ _ _ _) (shape _ _ _ _ _) f q a b

#print axioms divisor_of_remainder
#print axioms divisor_of_quotient

end LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
