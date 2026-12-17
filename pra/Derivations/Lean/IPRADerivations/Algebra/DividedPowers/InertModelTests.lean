import IPRADerivations.Algebra.DividedPowers.InertModelInputs
import IPRADerivations.Algebra.DividedPowers.InitialMap

/-! # The inert criterion for a scalar parameter from an odd rational map, with the theta test

`inert_scalar_inputs_of_model` returns the theta test of the model over the
quadratic packet. The criterion states it over the translated extension of
the weighted packet. The quadratic packet maps into that extension by
evaluation at the speed (`quadratic_inclusion`), and the initial coefficient
followed by a coefficient homomorphism is a ring homomorphism of table rings
(`initialMap`). Composing it with the realization of the model over the
quadratic packet gives a realization over the extension, at the image of the
parameter and with the speed, and `exists_translated_odd_tests` applies
there.

`inert_tests_of_model` therefore returns, from an odd rational map realized
over the quadratic packet at two precisions and a scalar parameter, every
hypothesis of the action form of the inert criterion except the three
scalar conditions of the theta data: the scalar `b` nonzero modulo `p`, the
packet, the extension with its maps, the speed, the generator with its
residue tests, the action of `p`, the action of the speed, a table `T` with
`T(0) = 1`, and the theta test with the constant `2·P'(0)`. The scalar
conditions follow from `inert_theta_scalars` when that constant is a
scalar. -/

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

/-- For a scalar parameter: the hypotheses of the inert criterion, with the action of the speed
and the theta test over the translated extension, from an odd rational map realized over the
quadratic packet at two precisions. -/
theorem inert_tests_of_model {L : Type*} [CommRing L] {v y : L} {V P W : Polynomial L}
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
      let hJ : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two
        (doubled_degree D (le_trans Common.one_le_two (inert_degree_two p hp.andE₁)))
      let hr : Γ ⊢[PRAAx] lt rr (pw q J) :=
        translated_relation_lt q p D u δ (le_trans Common.one_le_two hqD)
      let ctx : TableContext Γ := ⟨q,J,rr,s,d,hqD,hJ,hr⟩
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
      curveThetaTest ctx (inst2 packedEvalBody a x) (coeffZero q J) α δ t T
        (constantTable ctx (inst2 packedEvalBody εD ξ)) := by
  intro cD cE φD baseD speedD degD shiftD φE baseE speedE degE shiftE
  obtain ⟨gq, _, _, symD, _, _⟩ := exists_translated_odd_tests ids hv hp0 p (d+d) two
    (weightedRoot (pw p (d+d)) (pred (pw p (d+d))) δ) S₀ d
    (coeffScalar (pw p (d+d)) two (weightedRoot (pw p (d+d)) (pred (pw p (d+d))) δ) S₀ c)
    (basis (pw p (d+d)) two one) δ εD hp hqD Common.one_le_two hRD hd odd φD baseD speedD degD shiftD
  obtain ⟨gE, _, _, symE, _, _⟩ := exists_translated_odd_tests ids hv hp0 p (e+e) two
    (weightedRoot (pw p (e+e)) (pred (pw p (e+e))) δ) S₀ e
    (coeffScalar (pw p (e+e)) two (weightedRoot (pw p (e+e)) (pred (pw p (e+e))) δ) S₀ c)
    (basis (pw p (e+e)) two one) δ εE hp hqE Common.one_le_two hRE he1 odd φE baseE speedE degE shiftE
  have all := inert_scalar_inputs p d e S s S₀ c δ gq gE hp odd big miss hd he symE symD
  -- names of the packet of the criterion
  let D := inertDegree p
  let q := pw p (d+d)
  let a := coeffScale q D c (basis q D zero)
  let b := inertLeadingScalar p D a
  let u := pred q * primePowerInverse p (d+d) b
  let R := weightedRoot q p u
  let J := two * D
  let rr := translatedRelation q p D u δ
  let x := translationEmbeddingData q p D s u δ
  let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
  let ξ := packedEvalData q J rr s α two
  have h2 := hp.andE₁
  have qpos := le_trans Common.one_le_two hqD
  have hD1 : Γ ⊢[PRAAx] le one D := le_trans Common.one_le_two (inert_degree_two p h2)
  have hJ : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two (doubled_degree D hD1)
  have hr : Γ ⊢[PRAAx] lt rr (pw q J) := translated_relation_lt q p D u δ qpos
  let ctx : TableContext Γ := ⟨q,J,rr,s,d,hqD,hJ,hr⟩
  have inputs := all.andE₁
  have seeds := inputs.andE₂.andE₁
  have split := seeds.andE₁
  have hα := seeds.andE₂.andE₂.andE₂.andE₂.andE₁
  have sqα := seeds.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hom := split.andE₂.andE₂.andE₁
  have inc := quadratic_inclusion q S₀ J rr s α δ hqD hJ hr hα sqα
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := weighted_root_lt q p D u qpos hD1
  have ea : Γ ⊢[PRAAx] a ≐ coeffScalar q D R S c :=
    scalar_right_congr q D c (MonicCoefficients.unit_basis q D R S hqD hD1 hR).eqSymm
  have hpar := (scalar_parameter_image packedEvalBody packedEvalBody q two _ S₀ D R S J rr s _ x c
    qpos inc.andE₁ hom).eqTrans (congrInst2 packedEvalBody ea.eqSymm (.eqRefl _))
  -- the realization over the extension
  let ι : Carrier cD →+* Carrier ctx := initialMap cD ctx packedEvalBody ξ inc.andE₁ hd
  let φ : L →+* Carrier ctx := ι.comp φD
  have base : φ v = constantTable ctx (inst2 packedEvalBody a x) := by
    show ι (φD v) = _
    rw [baseD]
    exact (initialMap_constant cD ctx packedEvalBody ξ inc.andE₁ hd _).trans (constant_table_congr ctx hpar)
  have speed : φ y = constantTable ctx α := by
    show ι (φD y) = _
    rw [speedD]
    exact (initialMap_constant cD ctx packedEvalBody ξ inc.andE₁ hd _).trans
      (constant_table_congr ctx inc.andE₂)
  have scal : ι (tableScalar cD δ) = tableScalar ctx δ :=
    (initialMap_constant cD ctx packedEvalBody ξ inc.andE₁ hd _).trans
      (constant_table_congr ctx (map_scalar_value packedEvalBody q two _ S₀ q J rr s ξ δ qpos qpos inc.andE₁))
  have deg : tableScalar ctx δ = 2 * (r : Carrier ctx) + 1 := by
    rw [← scal, degD]
    simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
  have shift : constantTable ctx (inst2 packedEvalBody εD ξ) = 2 * φ (P.coeff 1) := by
    have h := congrArg ι shiftD
    rw [initialMap_constant cD ctx packedEvalBody ξ inc.andE₁ hd] at h
    show constantTable ctx (inst2 packedEvalBody εD ξ) = 2 * ι (φD (P.coeff 1))
    simpa only [map_mul, map_ofNat] using h
  obtain ⟨g, t, T, sym, hT, theta⟩ := exists_translated_odd_tests ids hv hp0 p (d+d) J rr s d
    (inst2 packedEvalBody a x) α δ (inst2 packedEvalBody εD ξ) hp hqD hJ hr hd odd φ base speed deg shift
  exact ⟨g, t, T, inputs, sym, hT, theta⟩

#print axioms inert_tests_of_model

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
