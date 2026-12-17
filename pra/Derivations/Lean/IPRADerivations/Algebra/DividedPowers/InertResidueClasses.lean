import IPRADerivations.Algebra.DividedPowers.CubicInertThreeModFour
import IPRADerivations.Algebra.DividedPowers.SepticInertThreeModFour
import IPRADerivations.Algebra.DividedPowers.LemniscaticTheta
import IPRADerivations.Algebra.PolynomialWords.RootlessNonresidue

/-! # The inert hypotheses of three curves on residue classes of the prime

The theorems `cubic_inert_mod_four`, `septic_inert_mod_four` and
`lemniscatic_inert_hypotheses` supply the hypotheses of the inert criterion for
the curves of discriminant `−3`, `−7` and `−4`, for a prime `p` given by a term,
and assume that `X² + δ` has no root modulo `p`. By quadratic reciprocity that
assumption is a residue class of `p` (`PolynomialWords.RootlessNonresidue`), so
the three statements hold with a congruence on `p` as the only arithmetic
hypothesis:

* `cubic_inert_class`: every prime `p ≡ 11 (mod 12)`;
* `septic_inert_class`: every prime `p ≡ 3, 19, 27 (mod 28)` other than `3`;
* `lemniscatic_inert_class`: every prime `p ≡ 3 (mod 4)`.

The conclusions are those of the three theorems, word for word. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot weighted_root_lt noRoot_not_dvd
  noRoot_three_mod_twelve noRoot_seven_mod_twenty_eight noRoot_one_mod_four)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open ModularArithmetic (primePowerInverse prime_power_inverse three_mod_four)
open ExponentialScales (inertDegree)
open WordField (maximal)
open Coefficients
open TableRing OrdinaryRing RationalMap
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The inert hypotheses for the curve of discriminant `−3` at every prime `p ≡ 11 (mod 12)`. -/
theorem cubic_inert_class (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h12 : Γ ⊢[PRAAx] rem p (num 12) ≐ num 11)
    (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 48) ((half H + one) * (half H + one))
    ∃ g t T : PTm n,
      let δ := (num 3 : PTm n)
      let D := inertDegree p
      let q := pw p (d+d)
      let a := coeffScale q D c (basis q D zero)
      let b := inertLeadingScalar p D a
      let j := primePowerInverse p (d+d) b
      let u := pred q * j
      let R := weightedRoot q p u
      let J := two * D
      let rr := translatedRelation q p D u δ
      let x := translationEmbeddingData q p D s u δ
      let yy := translatedData q D R S δ
      let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
      let G := maximal p two (rem δ p)
      let l := rem G p
      let m := coef p G one
      let cn := primePowerInverse p one (mixedNorm δ l m)
      let Z := mixedSpeed q J rr s l m α
      let e₀ := two * ((primePowerInverse p (d+d) two * primePowerInverse p (d+d) two) * (c*c))
      let hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let hJ : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two
        (doubled_degree D (le_trans Common.one_le_two (inert_degree_two p hp.andE₁)))
      let hr : Γ ⊢[PRAAx] lt rr (pw q J) :=
        translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
      let ctx : TableContext Γ := ⟨q,J,rr,s,d,hq,hJ,hr⟩
      let i2 := primePowerInverse p (d+d) two
      let iδ := primePowerInverse p (d+d) δ
      let w₀ := pred q * (i2 * e₀)
      let H := inst2 packedEvalBody (coeffScalar q D R S (iδ * (p * (i2 * w₀)))) x
      (Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏
          (splitCoeffMap packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            coeffLinear packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            inverseNormResidue p (d+d) J rr s Z cn (inverseNormError p (d+d) J rr s Z cn) ⋏
            primitiveResidue p (d+d) J rr s (coeffLift p (d+d) J rr s Z) (pred (pw p two)) ⋏
            coeffMul q J rr s (coeffUnit q J rr s) α ≐ α ⋏
            coeffMul q J rr s α α ≐ coeffScale q J (pred q) (coeffScalar q J rr s δ) ⋏
            le one l ⋏ le one m ⋏ neg (dvd p cn) ⋏ rem (cn * mixedNorm δ l m) p ≐ one) ⋏
          scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p)) ∧
      (Γ ⊢[PRAAx] jetRescale q J rr s (succ d) α
          (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) ≐
        evalJet q J rr s d (succ d) (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) g) ∧
      (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q J rr s) ∧
      (Γ ⊢[PRAAx] coeffScale q J one H ≐ H ⋏
        coeffScale q J (pred q) (coeffScalar q J rr s e₀) ≐ coeffScale q J two (coeffScalar q J rr s w₀) ⋏
        coeffAdd q J (coeffScale q J p (coeffScalar q J rr s w₀))
          (coeffMul q J rr s (coeffPower q J rr s α two) H) ≐ coeffScale q J δ H) ∧
      curveThetaTest ctx (inst2 packedEvalBody a x) (coeffZero q J) α δ t T
        (constantTable ctx (coeffScalar q J rr s e₀)) := by
  have c := noRoot_three_mod_twelve hp h12
  exact cubic_inert_mod_four p d S s S₀ hp c.andE₁ c.andE₂ hd

/-- The inert hypotheses for the curve of discriminant `−7` at every prime `p ≡ 3, 19, 27 (mod 28)`
other than `3`. -/
theorem septic_inert_class (p d S s S₀ : PTm n) {r : ℕ} (class28 : r = 3 ∨ r = 19 ∨ r = 27)
    (hp : Γ ⊢[PRAAx] prime p) (h28 : Γ ⊢[PRAAx] rem p (num 28) ≐ num r)
    (three : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero)) (hd : Γ ⊢[PRAAx] le one d) :
    let e := p*p+p*p+p+p
    let K := (d+d) + (e+e)
    let H := half p * pw p (pred K)
    let c := pw (num 63) ((half H + one) * (half H + one))
    ∃ g t T : PTm n,
      let δ := (num 7 : PTm n)
      let D := inertDegree p
      let q := pw p (d+d)
      let a := coeffScale q D c (basis q D zero)
      let b := inertLeadingScalar p D a
      let j := primePowerInverse p (d+d) b
      let u := pred q * j
      let R := weightedRoot q p u
      let J := two * D
      let rr := translatedRelation q p D u δ
      let x := translationEmbeddingData q p D s u δ
      let yy := translatedData q D R S δ
      let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
      let G := maximal p two (rem δ p)
      let l := rem G p
      let m := coef p G one
      let cn := primePowerInverse p one (mixedNorm δ l m)
      let Z := mixedSpeed q J rr s l m α
      let e₀ := num 4 * (primePowerInverse p (d+d) (num 3) * (c*c))
      let hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let hJ : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two
        (doubled_degree D (le_trans Common.one_le_two (inert_degree_two p hp.andE₁)))
      let hr : Γ ⊢[PRAAx] lt rr (pw q J) :=
        translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
      let ctx : TableContext Γ := ⟨q,J,rr,s,d,hq,hJ,hr⟩
      let i2 := primePowerInverse p (d+d) two
      let iδ := primePowerInverse p (d+d) δ
      let w₀ := pred q * (i2 * e₀)
      let H := inst2 packedEvalBody (coeffScalar q D R S (iδ * (p * (i2 * w₀)))) x
      (Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏
          (splitCoeffMap packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            coeffLinear packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            inverseNormResidue p (d+d) J rr s Z cn (inverseNormError p (d+d) J rr s Z cn) ⋏
            primitiveResidue p (d+d) J rr s (coeffLift p (d+d) J rr s Z) (pred (pw p two)) ⋏
            coeffMul q J rr s (coeffUnit q J rr s) α ≐ α ⋏
            coeffMul q J rr s α α ≐ coeffScale q J (pred q) (coeffScalar q J rr s δ) ⋏
            le one l ⋏ le one m ⋏ neg (dvd p cn) ⋏ rem (cn * mixedNorm δ l m) p ≐ one) ⋏
          scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p)) ∧
      (Γ ⊢[PRAAx] jetRescale q J rr s (succ d) α
          (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) ≐
        evalJet q J rr s d (succ d) (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) g) ∧
      (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q J rr s) ∧
      (Γ ⊢[PRAAx] coeffScale q J one H ≐ H ⋏
        coeffScale q J (pred q) (coeffScalar q J rr s e₀) ≐ coeffScale q J two (coeffScalar q J rr s w₀) ⋏
        coeffAdd q J (coeffScale q J p (coeffScalar q J rr s w₀))
          (coeffMul q J rr s (coeffPower q J rr s α two) H) ≐ coeffScale q J δ H) ∧
      curveThetaTest ctx (inst2 packedEvalBody a x) (coeffZero q J) α δ t T
        (constantTable ctx (coeffScalar q J rr s e₀)) := by
  have c := noRoot_seven_mod_twenty_eight class28 hp h28
  exact septic_inert_mod_four p d S s S₀ hp c.andE₁ three c.andE₂ hd

/-- The inert hypotheses for the curve of discriminant `−4` at every prime `p ≡ 3 (mod 4)`. -/
theorem lemniscatic_inert_class (p d S s S₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h4 : Γ ⊢[PRAAx] rem p (num 4) ≐ num 3)
    (hd : Γ ⊢[PRAAx] le one d) :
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
      let i2 := primePowerInverse p (d+d) two
      let i1 := primePowerInverse p (d+d) one
      let w₀ := pred q * (i2 * zero)
      let H := inst2 packedEvalBody (coeffScalar q D R S (i1 * (p * (i2 * w₀)))) x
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
      (Γ ⊢[PRAAx] coeffScale q J one H ≐ H ⋏
        coeffScale q J (pred q) (coeffScalar q J rr s zero) ≐ coeffScale q J two (coeffScalar q J rr s w₀) ⋏
        coeffAdd q J (coeffScale q J p (coeffScalar q J rr s w₀))
          (coeffMul q J rr s (coeffPower q J rr s α two) H) ≐ coeffScale q J one H) ∧
      curveThetaTest ctx (inst2 packedEvalBody a x) (coeffZero q J) α one t T
        (constantTable ctx (coeffScalar q J rr s zero)) := by
  have f := three_mod_four p h4
  exact lemniscatic_inert_hypotheses p d S s S₀ hp f.andE₁ f.andE₂.andE₁ (noRoot_one_mod_four hp h4) hd

#print axioms cubic_inert_class
#print axioms septic_inert_class
#print axioms lemniscatic_inert_class

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
