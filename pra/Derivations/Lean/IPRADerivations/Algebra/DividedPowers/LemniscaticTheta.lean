import IPRADerivations.Algebra.DividedPowers.LemniscaticInert
import IPRADerivations.Algebra.DividedPowers.InertThetaScalars

/-! # All hypotheses of the inert criterion for `y² = x³ + x`

`lemniscatic_inert_tests` leaves out the three scalar conditions of the theta
data. For the automorphism of `y² = x³ + x` the denominator of the map is
`1`, so the constant of its theta test is zero, a scalar, and
`inert_theta_scalars` applies with `e₀ = 0`.

`lemniscatic_inert_hypotheses` collects, for every odd prime `p` with
`x² + 1` rootless and every length `d ≥ 1`, all hypotheses of the action form
of the inert criterion for `a = 0`, `δ = 1`: those of
`lemniscatic_inert_tests`, the normalization of the image of the quadratic
coefficient `h`, the relation `−e = 2w`, the balance, and the theta test
with the constant `e = 0·1`. No hypothesis concerns the curve. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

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

/-- Every hypothesis of the action form of the inert criterion, for the curve `y² = x³ + x` and
the discriminant `1`, at every odd prime with `x² + 1` rootless and every length. -/
theorem lemniscatic_inert_hypotheses (p d S s S₀ : PTm n)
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
  obtain ⟨g, t, T, inputs, sym, hT, theta⟩ := lemniscatic_inert_tests p d S s S₀ hp odd big miss hd
  refine ⟨g, t, T, inputs, sym, hT, ?_, ?_⟩
  · let D := inertDegree p
    let q := pw p (d+d)
    let a := coeffScale q D zero (basis q D zero)
    let u := pred q * primePowerInverse p (d+d) (inertLeadingScalar p D a)
    let R := weightedRoot q p u
    let J := two * D
    let rr := translatedRelation q p D u one
    let x := translationEmbeddingData q p D s u one
    let α := translatedSpeed p (d+d) D s u one (primePowerInverse p one one) (primePowerInverse p one two)
    have seeds := inputs.andE₂.andE₁
    have split := seeds.andE₁
    exact inert_theta_scalars packedEvalBody p (d+d) D R S J rr s x α one zero hp
      (le_trans hd (le_add_right d d)) odd miss split.andE₁ split.andE₂.andE₁ split.andE₂.andE₂.andE₁
      seeds.andE₂.andE₂.andE₂.andE₂.andE₁ seeds.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  · have h2 := hp.andE₁
    have hq : Γ ⊢[PRAAx] le two (pw p (d+d)) := le_trans h2 (le_base_pw (le_trans hd (le_add_right d d)))
    have qpos := le_trans Common.one_le_two hq
    have seeds := inputs.andE₂.andE₁
    have split := seeds.andE₁
    let D := inertDegree p
    let q := pw p (d+d)
    let a := coeffScale q D zero (basis q D zero)
    let u := pred q * primePowerInverse p (d+d) (inertLeadingScalar p D a)
    let J := two * D
    let rr := translatedRelation q p D u one
    let α := translatedSpeed p (d+d) D s u one (primePowerInverse p one one) (primePowerInverse p one two)
    have hJ : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two
      (doubled_degree D (le_trans Common.one_le_two (inert_degree_two p h2)))
    have hr : Γ ⊢[PRAAx] lt rr (pw q J) := translated_relation_lt q p D u one qpos
    let ctx : TableContext Γ := ⟨q,J,rr,s,d,hq,hJ,hr⟩
    have inc := quadratic_inclusion q S₀ J rr s α one hq hJ hr
      seeds.andE₂.andE₂.andE₂.andE₂.andE₁ seeds.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    have z1 : Γ ⊢[PRAAx] inst2 packedEvalBody (coeffZero q two) (packedEvalData q J rr s α two) ≐
        coeffZero q J := inc.andE₁.andE₁
    have z2 : Γ ⊢[PRAAx] coeffScalar q J rr s zero ≐ coeffZero q J :=
      ModularCoefficients.coeff_scale_dvd q J zero (coeffUnit q J rr s) qpos (rem_zero q)
    have cEq : constantTable ctx (inst2 packedEvalBody (coeffZero q two) (packedEvalData q J rr s α two)) =
        constantTable ctx (coeffScalar q J rr s zero) := constant_table_congr ctx (z1.eqTrans z2.eqSymm)
    show curveThetaTest ctx (inst2 packedEvalBody a (translationEmbeddingData q p D s u one))
      (coeffZero q J) α one t T (constantTable ctx (coeffScalar q J rr s zero))
    rw [← cEq]
    exact theta

#print axioms lemniscatic_inert_hypotheses

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
