import IPRADerivations.Algebra.DividedPowers.InertModelTests
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor
import IPRADerivations.Algebra.DividedPowers.TableConstantSub
import IPRADerivations.Algebra.FiniteSeries.TowerRoot

/-! # The inert criterion for the curve `y² = x³ + x`, at every prime `p ≡ 3 (mod 4)`

The curve with parameter `a = 0` has the automorphism `(x, y) ↦ (−x, i·y)`.
In the language of odd rational maps it is the map with numerator `−X`,
denominator `1`, velocity `i` and degree `1`, and it satisfies the identities
`OddIdentities 0 i (−X) 1 (C i) 0` over any commutative ring with an element
`i`, `i² = −1` (`gaussian_odd_identities`).

Over the quadratic packet `(ℤ/q)[w]/(w² + 1)` the generator is such an
element (`quadratic_generator_square`), so the model is realized there with
no hypothesis. `inert_tests_of_model` then gives, for every odd prime `p`
with `x² + 1` rootless modulo `p` and every length `d ≥ 1`, at precision
`p^(d+d)`: the scalar `b` nonzero modulo `p`, the weighted packet with unit
`−1/b`, its translated extension with the maps, the speed, the generator
with its residue tests, the action of `p`, the action of the speed, and the
theta test (`lemniscatic_inert_tests`).

This is a complete instance of the reduction: the hypotheses of the action
form of the inert criterion, other than the three scalar conditions of the
theta data, hold for an actual curve with complex multiplication, uniformly
in the prime. The discriminant is `1`; nothing is claimed for the curve of
the intended family. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

/-- The automorphism of order four of `y² = x³ + x` as an odd rational map. -/
theorem gaussian_odd_identities {L : Type*} [CommRing L] (y : L) (hy : y * y = -1) :
    OddIdentities (0 : L) y (-Polynomial.X) 1 (Polynomial.C y) 0 := by
  have hC : (Polynomial.C y : Polynomial L) * Polynomial.C y = -1 := by
    rw [← Polynomial.C_mul, hy, Polynomial.C_neg, Polynomial.C_1]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [_root_.one_pow, Polynomial.derivative_neg, Polynomial.derivative_X,
      Polynomial.derivative_one, MulZeroClass.mul_zero, _root_.one_mul, _root_.sub_zero]
    linear_combination -hC
  · simp only [H, K, _root_.one_pow, _root_.one_mul, _root_.mul_one, Polynomial.derivative_C,
      Polynomial.derivative_one, MulZeroClass.mul_zero, _root_.sub_zero, MulZeroClass.zero_mul, _root_.zero_add,
      map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, _root_.zero_pow, _root_.add_zero,
      neg_sq]
  · simp only [H, K, Polynomial.derivative_one, MulZeroClass.mul_zero, MulZeroClass.zero_mul, _root_.sub_zero,
      _root_.zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, _root_.add_zero, Nat.cast_zero,
      _root_.zero_add, map_one, _root_.one_mul, Polynomial.coeff_one, one_ne_zero, ↓reduceIte,
      map_zero, _root_.one_pow, _root_.mul_one, _root_.mul_neg]
    linear_combination (-(Polynomial.X : Polynomial L)) * hC

#print axioms gaussian_odd_identities

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open ModularArithmetic (primePowerInverse)
open ExponentialScales (inertDegree)
open WordField (maximal)
open Coefficients
open TableRing OrdinaryRing RationalMap
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [PackedMonicCoefficients] in
/-- In the table ring of the quadratic packet `w² = −δ`, the generator squares to `−δ`. -/
theorem quadratic_generator_square (q S₀ N δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (hR : Γ ⊢[PRAAx] lt (weightedRoot q (pred q) δ) (pw q two)) :
    let c : TableContext Γ := ⟨q,two,weightedRoot q (pred q) δ,S₀,N,hq,Common.one_le_two,hR⟩
    constantTable c (basis q two one) * constantTable c (basis q two one) = -tableScalar c δ := by
  intro c
  letI : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  let R₂ := weightedRoot q (pred q) δ
  have red : Γ ⊢[PRAAx] coeffScale q two one (basis q two one) ≐ basis q two one :=
    generator_reduced q two R₂ S₀ hq (le_refl two) hR
  have square : Γ ⊢[PRAAx] coeffMul q two R₂ S₀ (basis q two one) (basis q two one) ≐
      coeffScale q two (pred q) (coeffScalar q two R₂ S₀ δ) :=
    (coeff_power_two_eq_mul q two R₂ S₀ (basis q two one) hq Common.one_le_two hR red).eqSymm.eqTrans
      (MonicCoefficients.weighted_root_power q (pred q) two S₀ δ hq (le_refl two))
  exact (constant_table_mul c _ _).symm.trans ((constant_table_congr c square).trans
    (of_table_const_neg c _))

/-- Every hypothesis of the action form of the inert criterion other than the three scalar
conditions of the theta data, for the curve `y² = x³ + x` and the discriminant `1`, at every odd
prime with `x² + 1` rootless and every length. -/
theorem lemniscatic_inert_tests (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p one) (hd : Γ ⊢[PRAAx] le one d) :
    ∃ g t T : PTm n,
      let D := inertDegree p
      let q := pw p (d+d)
      let a := coeffScale q D zero (basis q D zero)
      let b := inertLeadingScalar p D a
      let j := primePowerInverse p (d+d) b
      let u := pred q * j
      let R := weightedRoot q p u
      let J := two * D
      let rr := translatedRelation q p D u one
      let x := translationEmbeddingData q p D s u one
      let yy := translatedData q D R S one
      let α := translatedSpeed p (d+d) D s u one (primePowerInverse p one one) (primePowerInverse p one two)
      let G := maximal p two (rem one p)
      let l := rem G p
      let m := coef p G one
      let cn := primePowerInverse p one (mixedNorm one l m)
      let Z := mixedSpeed q J rr s l m α
      let ξ := packedEvalData q J rr s α two
      let hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let hJ : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two
        (doubled_degree D (le_trans Common.one_le_two (inert_degree_two p hp.andE₁)))
      let hr : Γ ⊢[PRAAx] lt rr (pw q J) :=
        translated_relation_lt q p D u one (le_trans Common.one_le_two hq)
      let ctx : TableContext Γ := ⟨q,J,rr,s,d,hq,hJ,hr⟩
      (Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏
          (splitCoeffMap packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            coeffLinear packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            inverseNormResidue p (d+d) J rr s Z cn (inverseNormError p (d+d) J rr s Z cn) ⋏
            primitiveResidue p (d+d) J rr s (coeffLift p (d+d) J rr s Z) (pred (pw p two)) ⋏
            coeffMul q J rr s (coeffUnit q J rr s) α ≐ α ⋏
            coeffMul q J rr s α α ≐ coeffScale q J (pred q) (coeffScalar q J rr s one) ⋏
            le one l ⋏ le one m ⋏ neg (dvd p cn) ⋏ rem (cn * mixedNorm one l m) p ≐ one) ⋏
          scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p)) ∧
      (Γ ⊢[PRAAx] jetRescale q J rr s (succ d) α
          (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) ≐
        evalJet q J rr s d (succ d) (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) g) ∧
      (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q J rr s) ∧
      curveThetaTest ctx (inst2 packedEvalBody a x) (coeffZero q J) α one t T
        (constantTable ctx (inst2 packedEvalBody (coeffZero q two) ξ)) := by
  let e := p * p + p * p + p + p
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have p2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ pos pos
  have he1 : Γ ⊢[PRAAx] le one e :=
    le_trans p2 (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p)) (le_add_right _ p))
  have hqD : Γ ⊢[PRAAx] le two (pw p (d+d)) := le_trans h2 (le_base_pw (le_trans hd (le_add_right d d)))
  have hqE : Γ ⊢[PRAAx] le two (pw p (e+e)) := le_trans h2 (le_base_pw (le_trans he1 (le_add_right e e)))
  have hRD := weighted_root_lt (pw p (d+d)) (pred (pw p (d+d))) two one
    (le_trans Common.one_le_two hqD) Common.one_le_two
  have hRE := weighted_root_lt (pw p (e+e)) (pred (pw p (e+e))) two one
    (le_trans Common.one_le_two hqE) Common.one_le_two
  let cD : TableContext Γ :=
    ⟨pw p (d+d),two,weightedRoot (pw p (d+d)) (pred (pw p (d+d))) one,S₀,d,hqD,Common.one_le_two,hRD⟩
  let cE : TableContext Γ :=
    ⟨pw p (e+e),two,weightedRoot (pw p (e+e)) (pred (pw p (e+e))) one,S₀,e,hqE,Common.one_le_two,hRE⟩
  let wD : Carrier cD := constantTable cD (basis (pw p (d+d)) two one)
  let wE : Carrier cE := constantTable cE (basis (pw p (e+e)) two one)
  have one_D : tableScalar cD one = 1 := (table_scalar_num cD 1).trans Nat.cast_one
  have one_E : tableScalar cE one = 1 := (table_scalar_num cE 1).trans Nat.cast_one
  have zero_D : tableScalar cD zero = 0 := (table_scalar_num cD 0).trans Nat.cast_zero
  have zero_E : tableScalar cE zero = 0 := (table_scalar_num cE 0).trans Nat.cast_zero
  have sqD : wD * wD = -1 := by
    have h : wD * wD = -tableScalar cD one :=
      quadratic_generator_square (pw p (d+d)) S₀ d one hqD hRD
    rw [one_D] at h
    exact h
  have sqE : wE * wE = -1 := by
    have h : wE * wE = -tableScalar cE one :=
      quadratic_generator_square (pw p (e+e)) S₀ e one hqE hRE
    rw [one_E] at h
    exact h
  let y : Carrier cD × Carrier cE := (wD, wE)
  have hy : y * y = -1 := Prod.ext sqD sqE
  have ids := gaussian_odd_identities y hy
  have c1 : (1 : Polynomial (Carrier cD × Carrier cE)).coeff 1 = 0 := by
    rw [Polynomial.coeff_one]
    exact if_neg (by decide)
  exact inert_tests_of_model ids (by simp) (by simp) p d e S s S₀ zero one
    (coeffZero (pw p (d+d)) two) (coeffZero (pw p (e+e)) two) hp odd big miss hd (le_refl e) he1
    hqD hqE hRD hRE
    (RingHom.fst _ _) (by rw [map_zero]; exact zero_D.symm) rfl
    (by rw [one_D, Nat.cast_zero, MulZeroClass.mul_zero, _root_.zero_add])
    ((constant_table_zero cD).trans (by rw [c1, map_zero, MulZeroClass.mul_zero]))
    (RingHom.snd _ _) (by rw [map_zero]; exact zero_E.symm) rfl
    (by rw [one_E, Nat.cast_zero, MulZeroClass.mul_zero, _root_.zero_add])
    ((constant_table_zero cE).trans (by rw [c1, map_zero, MulZeroClass.mul_zero]))

#print axioms quadratic_generator_square
#print axioms lemniscatic_inert_tests

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
