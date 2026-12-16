import IPRADerivations.Algebra.DividedPowers.InertWeightedAction
import IPRADerivations.Algebra.DividedPowers.TranslatedInertSeeds

/-! # The inert criterion from one statement on the reduced curve

For an odd prime `p` and `δ` with `x² + δ` rootless modulo `p`, let `D` be the
inert degree `p² − 1` and `A` the reduction modulo `p` of the curve
parameter `a`. One statement on the truncated polynomial algebra of width `D`
over the prime field is assumed: the multiplication series of `p` at `A`
vanishes below `p²`, at one length `e ≥ 2p² + 2p`.

From it `inert_action_inputs` derives, at every length `d ≥ 1` and precision
`p^(d+d)`, every hypothesis of the action form of the inert criterion
(`inert_action_tests`) that concerns the scalar, the packet, the extension,
the speed and the generator:

* `hb`: the scalar `b = inertLeadingScalar p D a` is nonzero modulo `p`;
* the conjuncts of `data` other than the action of the speed: `splitCoeffMap`
  and `coeffLinear` for the translated extension of the weighted packet with
  unit `−1/b`, `inverseNormResidue` for the generator and `primitiveResidue`
  of order `p² − 1` for its lift, and `scalarCurveAction` for multiplication
  by `p` with the scalar `b`;
* `hα`, `sqα`, `hl`, `hm`, `hc`, `inv`.

The hypotheses of that criterion not produced here are the action of the
speed on the translated coordinate and the theta data. The assumed vanishing
follows from the action of the speed at the length `e`, in the split extension
of any weighted packet (`weighted_reduced_vanish`). -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open ModularArithmetic (primePowerInverse)
open ExponentialScales (inertDegree)
open WordField (maximal)
open Coefficients
open TableRing
open OrdinaryRing

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- From the vanishing below `p²` of the reduced multiplication series at one long length: the
scalar, the packet, the extension, the speed, the generator and the action of `p` of the inert
criterion, at every length. -/
theorem inert_action_inputs (p d e S s a δ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (he : Γ ⊢[PRAAx] le (p * p + p * p + p + p) e)
    (van : let D := inertDegree p
      Γ ⊢[PRAAx] jetVanish p D (succ e)
        (scalarAction p D zero zero e (inst2 projectBody a (pairT p D)) p) (p * p)) :
    let D := inertDegree p
    let b := inertLeadingScalar p D a
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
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
    Γ ⊢[PRAAx] neg (rem b p ≐ zero) ⋏
      (splitCoeffMap packedEvalBody evenRetraction q D R S J r s x y ⋏
        coeffLinear packedEvalBody evenRetraction q D R S J r s x y ⋏
        inverseNormResidue p (d+d) J r s Z c (inverseNormError p (d+d) J r s Z c) ⋏
        primitiveResidue p (d+d) J r s (coeffLift p (d+d) J r s Z) (pred (pw p two)) ⋏
        coeffMul q J r s (coeffUnit q J r s) α ≐ α ⋏
        coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ) ⋏
        le one l ⋏ le one m ⋏ neg (dvd p c) ⋏ rem (c * mixedNorm δ l m) p ≐ one) ⋏
      scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p) := by
  intro D b q j u R J r x y α G l m c Z
  have act := inert_action_at_length p d e S a hp odd hd he van
  exact .andI act.andE₁
    (.andI (translated_inert_seeds p d S s b δ hp hd odd act.andE₁ miss) act.andE₂)

#print axioms inert_action_inputs

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
