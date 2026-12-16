import IPRADerivations.Algebra.DividedPowers.TranslatedInertData
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeeds

/-! # The extension, the speed and the generator of the inert case, at every inert prime

`translated_inert_seeds` collects, for an odd prime `p`, a scalar `b` nonzero
modulo `p` and `δ` with `x² + δ` rootless modulo `p`, everything the inert
criterion `inert_polynomial_tests` asks about the coefficient extension, the
speed and the generator, in the form of its hypotheses:

* the first four conjuncts of `data`: `splitCoeffMap`, `coeffLinear`,
  `inverseNormResidue` for the generator `Z = l + m·α` and
  `primitiveResidue` of order `p² − 1` for its lift;
* `hα`, `sqα`: the speed is fixed by the unit and has square `−δ`;
* `hl`, `hm`, `hc`, `inv`: the coordinates are positive, the inverse norm `c`
  is prime to `p` and `c·(l² + δm²) ≡ 1`.

The extension is the translated one (`translated_inert_data`), the speed is
`translatedSpeed`, and the generator with its two residue tests is the one
`quadratic_seeds` finds in the quadratic field. Nothing is assumed beyond the
prime, its parity, `b` and the rootless quadratic. The remaining hypotheses of
the criterion are the congruence `primeSquareResidue` on the derivative of
order `p²`, the certificate of the action at `α`, and the theta data. -/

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

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- The split extension, the speed, the generator and its residue tests at an inert prime. -/
theorem translated_inert_seeds (p d S s b δ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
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
  intro q j D u R J r x y α G l m c Z
  have h2 := hp.andE₁
  have hk : Γ ⊢[PRAAx] le one (d+d) := le_trans hd (le_add_right d d)
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have hJ : Γ ⊢[PRAAx] le one J :=
    le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two (inert_degree_two p h2)))
  have hr : Γ ⊢[PRAAx] lt r (pw q J) := translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
  have data := translated_inert_data p d S s b δ hp hd odd hb miss
  have seeds := quadratic_seeds hp hk hJ hr miss data.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂
  exact .andI data.andE₁ (.andI data.andE₂.andE₁
    (.andI seeds.andE₂.andE₂.andE₂.andE₂.andE₁ (.andI seeds.andE₂.andE₂.andE₂.andE₂.andE₂
      (.andI data.andE₂.andE₂.andE₁ (.andI data.andE₂.andE₂.andE₂
        (.andI seeds.andE₁ (.andI seeds.andE₂.andE₁
          (.andI seeds.andE₂.andE₂.andE₁ seeds.andE₂.andE₂.andE₂.andE₁))))))))

#print axioms translated_inert_seeds

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
