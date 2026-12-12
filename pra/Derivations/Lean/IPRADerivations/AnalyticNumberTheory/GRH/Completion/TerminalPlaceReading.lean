import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceLog
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalLogarithmProperness

/-! One finite-sample estimate of the signed cap logarithm. The mesh M
of the arithmetic weights and the sampling clock p are independent once
M ≤ 2^p. The integer exponents contribute four mesh units each. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceReading

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_represents)
open GaussianNamedDifference (difference_distance)
open GaussianPositiveRationalLogarithm (sample source)
open GaussianPositiveRationalLogarithmProperness (sample_interval_error)
open GaussianRationalDistanceOrder
  (distance_congr distance_triangle_same distance_radius_mono_den distance_symmetric)
open GaussianRationalHorner (represents canonical_unique represents_congr)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical qsub_represents)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalGaussianEmbedding (embed embed_congr embed_canonical embed_from_representation native)
open RationalGaussianNameEmbedding (distance_from_radius)
open RationalHarmonicInterval (horizon interval common numerator at_common common_value refinement)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalPrimeProductHeight (numeratorProduct denominatorProduct powerCaps)
open TerminalPlaceLog (weight total support bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem difference (q r s F : PTm n) (a b c : ZT n) (hF : Γ ⊢[PRAAx] le one F)
    (left : Γ ⊢[PRAAx] represents q (native a) F) (right : Γ ⊢[PRAAx] represents r (native b) F)
    (target : Γ ⊢[PRAAx] RationalArithmetic.represents s c F)
    (eq : ZT.toZ Γ a - ZT.toZ Γ b = ZT.toZ Γ c) :
    Γ ⊢[PRAAx] qsub q r ≐ embed s := by
  refine canonical_unique _ _ _ _ (qsub_canonical q r) (embed_canonical s) hF
    (represents_congr (.eqRefl _) ?_ (.eqRefl _) (qsub_represents q r _ _ F hF left right))
    (embed_from_representation s c F target)
  apply GaussianRootAlgebra.equal_of_values
  · simpa only [GaussianRootAlgebra.re_sub,native,ComplexLogarithmRemainder.eval_re_code] using eq
  · simp only [GaussianRootAlgebra.im_sub,native,ComplexLogarithmRemainder.eval_im_code,
      ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_zero]

theorem interval_ratio (a b M : PTm n) :
    Γ ⊢[PRAAx] qsub (embed (interval a one M)) (embed (interval b one M)) ≐ embed (interval a b M) := by
  let L := horizon a one M+horizon b one M+horizon a b M
  have x : Γ ⊢[PRAAx] le (horizon a one M) L := le_trans (le_add_right _ _) (le_add_right _ _)
  have y : Γ ⊢[PRAAx] le (horizon b one M) L := le_trans (le_add_left _ _) (le_add_right _ _)
  have z : Γ ⊢[PRAAx] le (horizon a b M) L := le_add_left _ _
  refine (qsub_congr (embed_congr (at_common a one M L x).eqSymm)
    (embed_congr (at_common b one M L y).eqSymm)).eqTrans
      (Prf.eqTrans ?_ (embed_congr (at_common a b M L z)))
  refine difference _ _ _ _ _ _ _ (factorial_positive L)
    (embed_from_representation _ _ _ (common_value a one M L))
    (embed_from_representation _ _ _ (common_value b one M L)) (common_value a b M L) ?_
  simp only [numerator,ZT.toZ]
  ring

theorem signed (F m : PTm n) (w : ZT n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] qsub (radiusPoint (m*w.pos) F) (radiusPoint (m*w.neg) F) ≐
      embed (normalize (ZT.ofNat m*w) F) := by
  refine difference _ _ _ F (ZT.ofNat (m*w.pos)) (ZT.ofNat (m*w.neg)) _ hF
    (radius_represents _ _ hF) (radius_represents _ _ hF) (normalize_preserves_value _ _ hF) ?_
  simp only [ZT.toZ_mul,ZT.toZ_ofNat, Q.mk_mul, map_mul]
  unfold ZT.toZ
  ring

theorem at_mesh (p a b M : PTm n) (h : Γ ⊢[PRAAx] source a b)
    (hM : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le M (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (sample p a b) (embed (interval a b M)) (num 10) M := by
  let Q := GammaEulerConstantName.mesh p
  have hMQ : Γ ⊢[PRAAx] le M Q := le_trans hp (by
    change Γ ⊢[PRAAx] le (unit p) (num 4*unit p)
    ipra_le!)
  have hQ := le_trans hM hMQ
  have first := distance_radius_mono_den hM hp (sample_interval_error p a b h)
  have x := distance_from_radius _ _ _ _ hM (refinement a b M Q h.andE₁ h.andE₂ hM hQ)
  have y := distance_radius_mono_den hM hMQ
    (distance_from_radius _ _ _ _ hQ (refinement a b Q M h.andE₁ h.andE₂ hQ hM))
  have same : Γ ⊢[PRAAx] interval a b (Q*M) ≐ interval a b (M*Q) := by
    ipra_congr (interval (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl a,.eqRefl b,mul_comm Q M]
  have tail := distance_triangle_same _ _ _ _ _ _ hM (distance_symmetric _ _ _ _ hM y)
    (distance_congr (embed_congr same) (.eqRefl _) (.eqRefl _) (.eqRefl _) x)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hM first tail)

def error (T C m : PTm n) := num 10+num 4*(m*total T C)

theorem at_interval (T C m M L : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] support T C M L) :
    let U := numeratorProduct (powerCaps T C m) C
    let V := denominatorProduct (powerCaps T C m) C
    Γ ⊢[PRAAx] source U V ⋏ distanceBounded (embed (interval U V M))
      (embed (normalize (ZT.ofNat m*weight T C M L) (fact L))) (num 4*(m*total T C)) M := by
  intro U V
  ipra_rcases bounds T C m M L hM h as ⟨hu,hv⟩
  have src : Γ ⊢[PRAAx] source U V := .andI hu.andE₁ hv.andE₁
  have terms := distance_congr (interval_ratio U V M) (signed _ m (weight T C M L) (factorial_positive L))
    (.eqRefl _) (.eqRefl _) (difference_distance _ _ _ _ _ _ _ hM hu.andE₂ hv.andE₂)
  exact .andI src (distance_congr (.eqRefl _) (.eqRefl _) (by unfold total; ipra_ring) (.eqRefl _) terms)

theorem read (T C m M L p : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le M (unit p)) (h : Γ ⊢[PRAAx] support T C M L) :
    let U := numeratorProduct (powerCaps T C m) C
    let V := denominatorProduct (powerCaps T C m) C
    Γ ⊢[PRAAx] source U V ⋏ distanceBounded (sample p U V)
      (embed (normalize (ZT.ofNat m*weight T C M L) (fact L))) (error T C m) M := by
  intro U V
  ipra_rcases at_interval T C m M L hM h as ⟨src,terms⟩
  exact .andI src (distance_triangle_same _ _ _ _ _ _ hM (at_mesh p U V M src hM hp) terms)

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceReading
