import IPRADerivations.Algebra.DividedPowers.InertScalarInputs
import IPRADerivations.Algebra.DividedPowers.OddActionExistence

/-! # The inert criterion for a scalar parameter, from an odd rational map

The action of `w = √−δ` over the quadratic packet that `inert_scalar_inputs`
assumes is produced by `exists_translated_odd_tests` from an algebraic
model: a commutative ring `L` with elements `v`, `y` and polynomials `V`,
`P`, `W` satisfying the identities `OddIdentities v y V P W r` of an odd
rational map of the curve with parameter `v`, speed `y` and degree
`2r + 1`, together with a ring homomorphism from `L` to the table ring of
the quadratic packet that sends `v` to the scalar parameter and `y` to `w`.

`inert_scalar_inputs_of_model` composes the two. Given such homomorphisms at
the two places (precision `p^(e+e)` with length `e ≥ 2p² + 2p`, and precision
`p^(d+d)` with length `d`), it returns every hypothesis of the action form
of the inert criterion other than the theta data, for the weighted packet
with unit `−1/b` and its translated extension, and in addition the theta
test of the same map over the quadratic packet at the length `d`.

So for a scalar parameter the inert case is reduced to the model: the
endomorphism `√−δ` of the curve as an odd rational map over a ring that maps
to the quadratic packets `(ℤ/p^k)[w]/(w² + δ)`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot)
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

/-- For a scalar parameter: the hypotheses of the inert criterion other than the theta data, from
an odd rational map realized over the quadratic packet at two precisions. -/
theorem inert_scalar_inputs_of_model {L : Type*} [CommRing L] {v y : L} {V P W : Polynomial L}
    {r : ℕ} (ids : OddIdentities v y V P W r) (hv : V.coeff 0 = 0) (hp0 : P.coeff 0 = 1)
    (p d e S s S₀ c δ εD εE : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] le (p * p + p * p + p + p) e)
    (he1 : Γ ⊢[PRAAx] le one e)
    (hqD : Γ ⊢[PRAAx] le two (pw p (d+d))) (hqE : Γ ⊢[PRAAx] le two (pw p (e+e)))
    (hRD : Γ ⊢[PRAAx] lt (weightedRoot (pw p (d+d)) (pred (pw p (d+d))) δ) (pw (pw p (d+d)) two))
    (hRE : Γ ⊢[PRAAx] lt (weightedRoot (pw p (e+e)) (pred (pw p (e+e))) δ) (pw (pw p (e+e)) two)) :
    let cD : TableContext Γ :=
      ⟨pw p (d+d),two,weightedRoot (pw p (d+d)) (pred (pw p (d+d))) δ,S₀,d,hqD,Common.one_le_two,hRD⟩
    let cE : TableContext Γ :=
      ⟨pw p (e+e),two,weightedRoot (pw p (e+e)) (pred (pw p (e+e))) δ,S₀,e,hqE,Common.one_le_two,hRE⟩
    ∀ φD : L →+* Carrier cD,
      φD v = constantTable cD (coeffScalar cD.q two cD.R S₀ c) →
      φD y = constantTable cD (basis cD.q two one) →
      tableScalar cD δ = 2 * (r : Carrier cD) + 1 →
      constantTable cD εD = 2 * φD (P.coeff 1) →
    ∀ φE : L →+* Carrier cE,
      φE v = constantTable cE (coeffScalar cE.q two cE.R S₀ c) →
      φE y = constantTable cE (basis cE.q two one) →
      tableScalar cE δ = 2 * (r : Carrier cE) + 1 →
      constantTable cE εE = 2 * φE (P.coeff 1) →
    ∃ g t T : PTm n,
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
      let ξ := packedEvalData q J rr s α two
      (Γ ⊢[PRAAx] (neg (rem b p ≐ zero) ⋏
          (splitCoeffMap packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            coeffLinear packedEvalBody evenRetraction q D R S J rr s x yy ⋏
            inverseNormResidue p (d+d) J rr s Z cn (inverseNormError p (d+d) J rr s Z cn) ⋏
            primitiveResidue p (d+d) J rr s (coeffLift p (d+d) J rr s Z) (pred (pw p two)) ⋏
            coeffMul q J rr s (coeffUnit q J rr s) α ≐ α ⋏
            coeffMul q J rr s α α ≐ coeffScale q J (pred q) (coeffScalar q J rr s δ) ⋏
            le one l ⋏ le one m ⋏ neg (dvd p cn) ⋏ rem (cn * mixedNorm δ l m) p ≐ one) ⋏
          scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p)) ⋏
        jetRescale q J rr s (succ d) α (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x)) ≐
          evalJet q J rr s d (succ d) (translatedCoordinate p (d+d) J rr s d (inst2 packedEvalBody a x))
            (jetMap packedEvalBody (succ d) ξ g)) ∧
      (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit cD.q two cD.R S₀) ∧
      curveThetaTest cD (coeffScalar cD.q two cD.R S₀ c) (coeffZero cD.q two) (basis cD.q two one) δ t T
        (constantTable cD εD) := by
  intro cD cE φD baseD speedD degD shiftD φE baseE speedE degE shiftE
  obtain ⟨g, t, T, symD, hT, theta⟩ := exists_translated_odd_tests ids hv hp0 p (d+d) two
    (weightedRoot (pw p (d+d)) (pred (pw p (d+d))) δ) S₀ d
    (coeffScalar (pw p (d+d)) two (weightedRoot (pw p (d+d)) (pred (pw p (d+d))) δ) S₀ c)
    (basis (pw p (d+d)) two one) δ εD hp hqD Common.one_le_two hRD hd odd φD baseD speedD degD shiftD
  obtain ⟨gE, _, _, symE, _, _⟩ := exists_translated_odd_tests ids hv hp0 p (e+e) two
    (weightedRoot (pw p (e+e)) (pred (pw p (e+e))) δ) S₀ e
    (coeffScalar (pw p (e+e)) two (weightedRoot (pw p (e+e)) (pred (pw p (e+e))) δ) S₀ c)
    (basis (pw p (e+e)) two one) δ εE hp hqE Common.one_le_two hRE he1 odd φE baseE speedE degE shiftE
  exact ⟨g, t, T, inert_scalar_inputs p d e S s S₀ c δ g gE hp odd big miss hd he symE symD, hT, theta⟩

#print axioms inert_scalar_inputs_of_model

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
