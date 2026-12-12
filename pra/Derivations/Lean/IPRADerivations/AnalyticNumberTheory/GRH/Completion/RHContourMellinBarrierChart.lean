import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPlainChart
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Clear the rational barrier exponent into the ordinary Mellin
numerator while preserving its strict-right margin. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinBarrierChart

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (bounded_add bounded_mono bounded_neg bounded_scale normSq_one oneCode scale)
open DecayGridPoint (point_bounded re_point re_shifted sq_le_normSq translation_bounded)
open FarRightPrincipalChart (mellin_value negative_reciprocal)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerExponentCompactBounds (source)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerIntegrationByPartsLinear (coefficient_plus_one)
open GaussianEulerIntegrationByPartsParameterShift (shifted_coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (actual_inverse inverse separated)
open GaussianRationalHorner (ofGaussian ofGaussian_represents qadd)
open GaussianRationalLowerBounds (inverse_bound lower_congr lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open MellinBridgePower (mellinPoint)
open PrimeRemainderMellinStrictRight (gap)
open RationalArgmin (rationalLE)
open RetainedHorizontalContourGeometry (point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (z B C E : PTm n) := GaussianRootAlgebra.sub (scale E z) (scale (B*monus E C) oneCode)

theorem nonpositive_exponent (a b j : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let B := b*b
    let z := mellinPoint a b j (b*one) b
    Γ ⊢[PRAAx] rationalLE (fstT (coefficient (shifted z B) B)) (natCode zero) := by
  intro B z
  have hB := Common.one_le_mul b b hb hb
  have read := (shifted_coefficient z B hB).eqTrans
    ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
      (GaussianRationalLinearProduct.add_sub_right _ _ (GaussianRationalHorner.ofGaussian_canonical _ _ hB)))
  have rep := GaussianRationalHorner.scalar_congr (congrFst read).eqSymm (.eqRefl _) (.eqRefl _)
    (ofGaussian_represents z B hB).andE₁
  apply RationalArithmetic.order_of_representations _ _ _ _ B one rep (natCode_represents zero) hB (le_refl _)
  apply zle_of_toZ (b*a)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,z,re_point]
  ipra_simps
  ring

theorem read_numerator (z B C E : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] ofGaussian (numerator z B C E) (B*E) ≐
      qsub (ofGaussian z B) (radiusPoint (monus E C) E) := by
  ipra_gauss_eq with [hB,hE,Common.one_le_mul B E hB hE]
    using [numerator,GaussianDominantPairAlgebra.radiusNumerator]

theorem read_coefficient (z B C E : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E) :
    let W := numerator z B C E
    let D := B*E
    Γ ⊢[PRAAx] coefficient (shifted W D) D ≐
      qadd (coefficient (shifted z B) B) (qnegative (radiusPoint (monus E C) E)) := by
  intro W D
  have hD := Common.one_le_mul B E hB hE
  have read := read_numerator z B C E hB hE
  change Γ ⊢[PRAAx] ofGaussian W D ≐ _ at read
  ipra_gauss_eq with [read,shifted_coefficient W D hD,coefficient_plus_one W D hD,
    shifted_coefficient z B hB,coefficient_plus_one z B hB]

theorem fixed_gap (a b j C E : PTm n) (left : Γ ⊢[PRAAx] le (two*b) a) :
    let B := b*b
    let z := mellinPoint a b j (b*one) b
    Γ ⊢[PRAAx] gap (numerator z B C E) (B*E) one := by
  intro B z
  apply zle_of_toZ (E*(b*monus a (two*b))+B*monus E C)
  simp only [numerator,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_neg,GaussianRootAlgebra.re_sub,
    GaussianRootAlgebra.re_scale,GaussianRootAlgebra.re_one,ZT.toZ_ofNat,Q.mk_add,Q.mk_mul,map_add,map_mul,z,B]
  have ea := natEq (eq_add_of_le left)
  rw [re_point,ea]
  ipra_simps
  ring

theorem shifted_source (a b j C E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (right : Γ ⊢[PRAAx] le a (num 3*b))
    (vert : Γ ⊢[PRAAx] le j (two*b)) :
    let B := b*b
    let D := B*E
    let W := numerator (mellinPoint a b j (b*one) b) B C E
    Γ ⊢[PRAAx] source (shifted (shifted W D) D) (num 9) D one := by
  intro B D W
  have hD := Common.one_le_mul B E (Common.one_le_mul b b hb hb) hE
  have bar := bounded_scale (Γ := Γ) (B*monus E C)
    (le_congr (normSq_one).eqSymm (one_mul _).eqSymm (le_refl one))
  have initial := bounded_add (bounded_scale E (point_bounded (Γ := Γ) a b j one)) (bounded_neg bar)
  have all := bounded_add (bounded_add initial (translation_bounded D)) (translation_bounded D)
  have order : Γ ⊢[PRAAx] le (monus E C) E := Common.monus_le_self _ _
  refine .andI hD (.andI (le_refl _) (bounded_mono all ?_))
  dsimp only [B,D]
  ipra_le (𝔞 E*𝔞 b)*sl right + (𝔞 E*𝔞 b)*sl vert + (𝔞 b*𝔞 b)*sl order

theorem inverse_at_vertex (a b j C E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E) (left : Γ ⊢[PRAAx] le (two*b) a) :
    let B := b*b
    let D := B*E
    let W := shifted (numerator (mellinPoint a b j (b*one) b) B C E) D
    let s := point a b j (b*one)
    Γ ⊢[PRAAx] separated W D ⋏ bounded (inverse W D) one one ⋏
      qnegative (inverse W D) ≐ reciprocal (qsub s (radiusPoint C E)) := by
  intro B D W s
  let z := mellinPoint a b j (b*one) b
  let Z := numerator z B C E
  let r := E*b*monus a (two*b)+D+B*monus E C
  let x := qsub s (radiusPoint C E)
  have hB := Common.one_le_mul b b hb hb
  have hD := Common.one_le_mul B E hB hE
  have rr : Γ ⊢[PRAAx] le D r := le_trans (le_add_left _ _) (le_add_right _ _)
  have ea := natEq (eq_add_of_le left)
  have sq : ZT.toZ Γ (ComplexLogarithmRemainder.re W)^2 = (𝔞 r)^2 := by
    dsimp only [W]
    rw [re_shifted]
    simp only [numerator,GaussianRootAlgebra.re_sub,GaussianRootAlgebra.re_scale,
      GaussianRootAlgebra.re_one,r,D,B]
    rw [re_point,ea]
    ipra_simps
    ring
  have norm := le_trans (Common.mul_le_mul rr rr) (sq_le_normSq W r sq)
  have sep := Prf.andI hD (le_trans (Common.one_le_mul D D hD hD) norm)
  have low := lower_from_representation (ofGaussian W D) W D one one hD (le_refl _)
    (ofGaussian_represents W D hD) (le_congr (by ipra_ring) (by ipra_ring) norm)
  have rhs := read_numerator z B C E hB hE
  have base := mellin_value a b j one hb
  have beta := eq_add_of_le hC
  have read : Γ ⊢[PRAAx] ofGaussian W D ≐ qnegative x := by
    change Γ ⊢[PRAAx] ofGaussian (shifted Z D) D ≐ _
    ipra_gauss_eq with [rhs,base,hD,hE,beta,shifted_coefficient Z D hD,
      coefficient_plus_one Z D hD,coefficient_plus_one (shifted Z D) D hD]
      using [x,s,GaussianDominantPairAlgebra.radiusNumerator]
  have rightLower := ReferenceModelAlgebra.lower_negative _ one one
    (lower_congr read (.eqRefl _) (.eqRefl _) low)
  have canon := GaussianDeterminantSignTransport.negative_involution (Γ := Γ) x
    (GaussianRationalMetric.qsub_canonical _ _)
  have lowX := lower_congr canon (.eqRefl _) (.eqRefl _) rightLower
  have inv := negative_reciprocal _ _ read
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans (actual_inverse W D sep))
    (reciprocal_identity_of_lower _ one one (le_refl _) (le_refl _) lowX)
  exact .andI sep (.andI (inverse_bound _ one one (le_refl _) (le_refl _) low)
    ((GaussianInverseBinomialRows.negative_congr inv).eqTrans
      (GaussianDeterminantSignTransport.negative_involution _ (reciprocal_canonical _))))

#print axioms read_coefficient
#print axioms fixed_gap
#print axioms shifted_source
#print axioms inverse_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinBarrierChart
