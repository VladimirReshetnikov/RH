import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPrimePowerShifts
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicDivisor

/-! # A local divisibility test with a small auxiliary root shift

An integral quotient (1−ζ^j)(1−g)^(2e) / r^i suffices for the
cyclic divisor test at precision T, provided ζ has order p^(h+1)
and T·p^vₚ(j) ≤ (p−1)p^h. In particular T·j ≤ p^h suffices. The
quotient does not use powers depending on T.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMonicCyclicAction

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalCyclicAction (difference divisor divisor_of_cost)
open RationalDeterminantPrimeIntegral renaming integral → atPrime
open RationalDivision (rationalEq_trans)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra (determinant_congr_matEq)
open RationalMatrixValuation (determinant_cyclic_power exponent_of_radius_level radius_bound
  uniform_radius_level)
open RationalMonicConvolutionPlace (remainder_valuation)
open RationalMonicDivisibility (quotient of_quotient)
open RationalMonicDomain (domain)
open RationalMonicIteration (iterate shape)
open RationalMonicLattice (lattice)
open RationalMonicScalarNorm (multiplicationMatrix norm)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)
open RationalPrimeValuation (nonzero value value_power congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F G R W Z m i e j T h : PTm n}

theorem norm_power (k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hr : Γ ⊢[PRAAx] rowShape R m zero) (nz : Γ ⊢[PRAAx] nonzero (norm F R m)) :
    let x := norm F (iterate F R m scalarOne k) m
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) (ZT.ofNat k * value p (norm F R m)) := by
  have a := determinant_congr_matEq _ _ _ (power_action k hm len hf hr)
  have v := value_power _ _ k hp nz
  have b := congr_value _ _ _ hp v.andE₁ (rationalEq_trans a (determinant_cyclic_power _ _ _))
  exact .andI b.andE₁ (ZT.derive ((ZT.toZ_eq b.andE₂).trans (ZT.toZ_eq v.andE₂)))

def shiftedQuotient (F G R Z m i e : PTm n) :=
  let A := iterate F (oneMinus F G m) m scalarOne (two*e)
  let B := iterate F R m scalarOne i
  quotient F (productRemainder F Z A m) B m

theorem divisor_of_shift (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hr : Γ ⊢[PRAAx] rowShape R m zero)
    (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference (multiplicationMatrix F G m) m) m))
    (r : Γ ⊢[PRAAx] nonzero (norm F R m)) (z : Γ ⊢[PRAAx] nonzero (norm F Z m))
    (small : Γ ⊢[PRAAx] zle (ZT.ofNat T * value p (norm F Z m)) (ZT.ofNat m))
    (test : Γ ⊢[PRAAx] lattice p F (shiftedQuotient F G R Z m i e) m) :
    Γ ⊢[PRAAx] atPrime p (divisor p (multiplicationMatrix F G m) m (norm F R m) T e i) := by
  have g := congr_value _ _ _ hp free (difference_norm hm hf hg)
  have a := norm_power (two*e) hp hm len hf (oneMinus_shape F G m) g.andE₁
  have b := norm_power i hp hm len hf hr r
  have d := remainder_valuation _ _ _ _ _ hp hm len hf hz (shape _ _ _ _ _) z a.andE₁
  have cmp := of_quotient hp hm len hf (product_remainder_shape _ _ _ _) (shape _ _ _ _ _)
    test d.andE₁ b.andE₁
  refine divisor_of_cost hp free r ?_
  ipra_zle zsl small + 𝔞 T*zsl cmp with
    𝔞 T*(ZT.toZ_eq b.andE₂ - ZT.toZ_eq d.andE₂ - ZT.toZ_eq a.andE₂) -
      𝔞 (T*two*e)*ZT.toZ_eq g.andE₂

theorem divisor_of_radius (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hr : Γ ⊢[PRAAx] rowShape R m zero)
    (hw : Γ ⊢[PRAAx] rowShape W m zero) (field : Γ ⊢[PRAAx] domain F m)
    (ne : Γ ⊢[PRAAx] neg (isOne G m)) (r : Γ ⊢[PRAAx] nonzero (norm F R m))
    (root : Γ ⊢[PRAAx] primitiveAt p F W m h)
    (hT : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le one j)
    (level : Γ ⊢[PRAAx] le (T*pw p (val p j)) (pred p*pw p h))
    (test : Γ ⊢[PRAAx] lattice p F (shiftedQuotient F G R (rootShift F W m j) m i e) m) :
    Γ ⊢[PRAAx] atPrime p (divisor p (multiplicationMatrix F G m) m (norm F R m) T e i) := by
  have order := exponent_of_radius_level h hp hT level
  have shift := primitive_radius hp hm len hf hw field root hj order
  exact divisor_of_shift hp hm len hf hg hr (oneMinus_shape _ _ _)
    (free_of_residue hm len hf hg field ne) r shift.andE₁ (radius_bound h hp level shift.andE₂) test

theorem divisor_of_primitive_shift (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hr : Γ ⊢[PRAAx] rowShape R m zero)
    (hw : Γ ⊢[PRAAx] rowShape W m zero) (field : Γ ⊢[PRAAx] domain F m)
    (ne : Γ ⊢[PRAAx] neg (isOne G m)) (r : Γ ⊢[PRAAx] nonzero (norm F R m))
    (root : Γ ⊢[PRAAx] primitiveAt p F W m h)
    (hT : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le one j)
    (level : Γ ⊢[PRAAx] le (T*j) (pw p h))
    (test : Γ ⊢[PRAAx] lattice p F (shiftedQuotient F G R (rootShift F W m j) m i e) m) :
    Γ ⊢[PRAAx] atPrime p (divisor p (multiplicationMatrix F G m) m (norm F R m) T e i) := by
  exact divisor_of_radius hp hm len hf hg hr hw field ne r root hT hj
    (uniform_radius_level h hp level hj (le_refl _)) test

#print axioms divisor_of_radius
#print axioms norm_power
#print axioms divisor_of_shift
#print axioms divisor_of_primitive_shift

end LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
