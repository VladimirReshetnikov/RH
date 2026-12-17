import IPRADerivations.Algebra.DividedPowers.TranslatedInertSeeds
import IPRADerivations.Algebra.PolynomialWords.NumeralSplitting

/-! # The inert seeds at a prime that is a nonsquare modulo a numeral discriminant

`translated_inert_seeds` gives, for every prime `p` at which `X² + δ` has no
root, the coefficient extension with its two maps, the speed `α` with
`α² = −δ`, and the generator with its residue tests. For a numeral prime
`t ≡ 3 (mod 4)` and `δ = t`, rootlessness follows from quadratic reciprocity
(`PolynomialWords.noRoot_numeral_nonresidue`), so the same ten statements hold
at every odd prime `p ≠ t` that is a nonsquare modulo `t`
(`inert_seeds_nonresidue`); `inert_seeds_9239` is the instance `t = 9239`. The
prime `p` is a term. The conclusions are those of `translated_inert_seeds`,
copied by a script. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open ModularArithmetic (primePowerInverse)
open ExponentialScales (inertDegree)
open WordField (maximal)
open Coefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot_numeral_nonresidue nat_prime_9239)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocityGoal (signBit)
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- The ten inert seed statements at an odd prime `p ≠ t` that is a nonsquare modulo the numeral
prime `t ≡ 3 (mod 4)`, for `δ = t`. -/
theorem inert_seeds_nonresidue (p d S s b : PTm n) {t : ℕ} (ht : t.Prime) (t3 : t % 4 = 3)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (ne : Γ ⊢[PRAAx] neg (p ≐ num t)) (hs : Γ ⊢[PRAAx] signBit (num t) p ≐ one) :
    let δ := (num t : PTm n)
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let J := two * D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D s u δ
    let y := translatedData q D R S δ
    let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
    let G := maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let c := primePowerInverse p one (mixedNorm δ l m)
    let Z := mixedSpeed q J r s l m α
    Γ ⊢[PRAAx] splitCoeffMap packedEvalBody evenRetraction q D R S J r s x y ⋏
      coeffLinear packedEvalBody evenRetraction q D R S J r s x y ⋏
      inverseNormResidue p (d+d) J r s Z c (inverseNormError p (d+d) J r s Z c) ⋏
      primitiveResidue p (d+d) J r s (coeffLift p (d+d) J r s Z) (pred (pw p two)) ⋏
      coeffMul q J r s (coeffUnit q J r s) α ≐ α ⋏
      coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ) ⋏
      le one l ⋏ le one m ⋏ neg (dvd p c) ⋏ rem (c * mixedNorm δ l m) p ≐ one := by
  intro δ
  exact translated_inert_seeds p d S s b δ hp hd odd hb
    (noRoot_numeral_nonresidue ht t3 hp ((Mobius.rem_par p).eqSymm.eqTrans odd) ne hs)

/-- The ten inert seed statements for `δ = 9239` at an odd prime `p ≠ 9239` that is a nonsquare
modulo `9239`. -/
theorem inert_seeds_9239 (p d S s b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (ne : Γ ⊢[PRAAx] neg (p ≐ num 9239)) (hs : Γ ⊢[PRAAx] signBit (num 9239) p ≐ one) :
    let δ := (num 9239 : PTm n)
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let J := two * D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D s u δ
    let y := translatedData q D R S δ
    let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
    let G := maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let c := primePowerInverse p one (mixedNorm δ l m)
    let Z := mixedSpeed q J r s l m α
    Γ ⊢[PRAAx] splitCoeffMap packedEvalBody evenRetraction q D R S J r s x y ⋏
      coeffLinear packedEvalBody evenRetraction q D R S J r s x y ⋏
      inverseNormResidue p (d+d) J r s Z c (inverseNormError p (d+d) J r s Z c) ⋏
      primitiveResidue p (d+d) J r s (coeffLift p (d+d) J r s Z) (pred (pw p two)) ⋏
      coeffMul q J r s (coeffUnit q J r s) α ≐ α ⋏
      coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ) ⋏
      le one l ⋏ le one m ⋏ neg (dvd p c) ⋏ rem (c * mixedNorm δ l m) p ≐ one :=
  inert_seeds_nonresidue p d S s b nat_prime_9239 (by decide) hp hd odd hb ne hs

#print axioms inert_seeds_nonresidue
#print axioms inert_seeds_9239

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
