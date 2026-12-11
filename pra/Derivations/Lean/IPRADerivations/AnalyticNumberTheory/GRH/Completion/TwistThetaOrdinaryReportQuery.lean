import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRoundedReport
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedWideVertexAgreement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Transport the physical coordinates of the full report query to
the actual raw denominator of its canonical rational code. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportQuery

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re im eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianRationalHorner (canonical canonical_pair canonical_unique ofGaussian_canonical
  ofGaussian_represents represents_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded)
open GaussianRootAlgebra (equal_of_values equal_refl)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RationalArgmin (denominator_positive)
open RationalSupMetric (denominatorOf)
open RationalNormalForm (normalize_well_formed positive_integer_cancel)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (coordinate displacement ordinate)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedWideVertexAgreement (query_eq_vertex)
open RightGridVertexTranslation (centered_vertex_inner_disk vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (Q.mk Γ x)

private theorem scalar_cross (x E D : PTm n) (u v : ZT n)
    (hu : Γ ⊢[PRAAx] RationalArithmetic.represents x u E)
    (hv : Γ ⊢[PRAAx] RationalArithmetic.represents x v D) :
    Γ ⊢[PRAAx] ZT.eq (v*ZT.ofNat E) (u*ZT.ofNat D) := by
  apply positive_integer_cancel (denominatorOf x) _ _ (denominator_positive x)
  apply ZT.derive
  unfold RationalArithmetic.represents at hu hv
  have a := ZT.toZ_eq hu
  have b := ZT.toZ_eq hv
  ipra_simps
  linear_combination 𝔞 E*b-𝔞 D*a

/-- The original centered rational query meets the raw-coordinate and
disk guards used by the rounded report receiver. -/
theorem report_query_guards (J L H C E P B : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hE : Γ ⊢[PRAAx] le one E)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (left : Γ ⊢[PRAAx] le ((num 8*L+one)*E) ((num 16*L)*C))
    (right : Γ ⊢[PRAAx] le C E)
    (up : Γ ⊢[PRAAx] le P (E*H+B)) (down : Γ ⊢[PRAAx] le B (E*H+P)) :
    let z := centeredQuery J C E P B E
    let D := rawDen z
    Γ ⊢[PRAAx] canonical z ⋏ bounded z (innerNumerator J) (num 128) ⋏ bounded z (anchor J) one ⋏
      le ((num 8*L+one)*D+(num 16*L)*realNegative z) ((num 16*L)*realPositive J z) ⋏
      lt (realPositive J z) (two*D+realNegative z) ⋏
      le (imagPositive z) (D*H+imagNegative z) ⋏ le (imagNegative z) (D*H+imagPositive z) := by
  intro z D
  let j := monus (E*H+P) B
  let A := vertexNumerator J E H C j
  have hD := raw_den_positive (Γ := Γ) z
  have jRead : Γ ⊢[PRAAx] E*H+P ≐ B+j := eq_add_of_le down
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexPhase.numerator P B) (ComplexPhase.numerator j (E*H)) := by
    apply equal_of_values
    · simp only [ComplexPhase.numerator,eval_re_code]
    · simp only [ComplexPhase.numerator,eval_im_code]
      simp only [ZT.toZ]
      have eqRow := natEq jRead
      try ipra_simps
      linear_combination eqRow
  have imag : Γ ⊢[PRAAx] ordinate P B E ≐ ordinate j (E*H) E :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hE) (ofGaussian_canonical _ _ hE) hE
      (represents_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents _ _ hE))
      (ofGaussian_represents _ _ hE)
  have args : Γ ⊢[PRAAx] z ≐ centeredQuery J C E j (E*H) E :=
    qsub_congr (qadd_congr (.eqRefl _) imag) (.eqRefl _)
  have vertex := args.eqTrans (query_eq_vertex J E H C j hE)
  have rep := represents_congr vertex.eqSymm (equal_refl A) (.eqRefl _) (centered_vertex_represents J E H C j hE)
  have raw := raw_represents (Γ := Γ) z
  have reRead := ZT.toZ_eq (scalar_cross (fstT z) E D (re A) (re (rawGaussian z)) rep.andE₁ raw.andE₁)
  have imRead := ZT.toZ_eq (scalar_cross (sndT z) E D (im A) (im (rawGaussian z)) rep.andE₂ raw.andE₂)
  have er : Γ ⊢[PRAAx] E*realPositive J z ≐ E*realNegative z+D*C := by
    apply deriveNat
    simp only [realPositive,realNegative, A,vertexNumerator,ZT.toZ_mul,ZT.toZ_ofNat,eval_re_code] at reRead ⊢
    simp only [ZT.toZ] at reRead
    ipra_simps
    linear_combination reRead
  have ei : Γ ⊢[PRAAx] E*imagPositive z+D*B ≐ E*imagNegative z+D*P := by
    apply deriveNat
    simp only [imagPositive,imagNegative,A,vertexNumerator,ZT.toZ_mul,ZT.toZ_ofNat,eval_im_code] at imRead ⊢
    simp only [ZT.toZ] at imRead
    have row := natEq jRead
    ipra_simps
    linear_combination imRead-𝔞 D*row
  have real := natEq er
  have imag := natEq ei
  have cut : Γ ⊢[PRAAx] le ((num 8*L+one)*D+(num 16*L)*realNegative z) ((num 16*L)*realPositive J z) := by
    apply Common.mul_cancel_le hE
    ipra_le 𝔞 D*sl left using
      try ipra_simps
      linear_combination (16*𝔞 L)*real
  have endpoint : Γ ⊢[PRAAx] le (realPositive J z) (D+realNegative z) := by
    apply Common.mul_cancel_le hE
    ipra_le 𝔞 D*sl right using
      try ipra_simps
      linear_combination -real
  have strictly : Γ ⊢[PRAAx] lt (realPositive J z) (two*D+realNegative z) := by
    ipra_le sl endpoint + sl hD
  have top : Γ ⊢[PRAAx] le (imagPositive z) (D*H+imagNegative z) := by
    apply Common.mul_cancel_le hE
    ipra_le 𝔞 D*sl up using
      try ipra_simps
      linear_combination -imag
  have bottom : Γ ⊢[PRAAx] le (imagNegative z) (D*H+imagPositive z) := by
    apply Common.mul_cancel_le hE
    ipra_le 𝔞 D*sl down using
      try ipra_simps
      linear_combination imag
  have jMax : Γ ⊢[PRAAx] le j (two*(H*E)) := by
    have e := natEq jRead
    ipra_le sl up using
      try ipra_simps
      linear_combination e
  have hl : Γ ⊢[PRAAx] le E (two*C) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 16*L) by ipra_pos with [hL])
    ipra_le 2*sl left + 2*sl (zero_le E)
  have t₃₂ : Γ ⊢[PRAAx] le two (num 32 : PTm n) := by ipra_le!
  have t₄ : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le!
  have hleft : Γ ⊢[PRAAx] le E (num 32*C) :=
    le_trans hl (mul_le_mul_right C t₃₂)
  have hright : Γ ⊢[PRAAx] le C (num 4*E) :=
    le_trans right (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E t₄))
  have disk := GaussianRationalReciprocal.bound_congr vertex.eqSymm (.eqRefl _) (.eqRefl _)
    (centered_vertex_inner_disk J E H C j hE hleft hright jMax hH)
  have inner := equivalent_inner_radius J z disk
  have outer : Γ ⊢[PRAAx] bounded z (anchor J) one :=
    bounded_radius_mono _ _ _ _ _ (by ipra_le!) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (mul_comm (num 64) (anchor J)) (Common.monus_le_self _ _)) disk
  have can := GaussianRationalHorner.canonical_congr vertex
    (canonical_pair _ _ (normalize_well_formed _ _ hE) (normalize_well_formed _ _ hE))
  exact .andI can (.andI inner (.andI outer (.andI cut (.andI strictly (.andI top bottom)))))

#print axioms report_query_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportQuery
