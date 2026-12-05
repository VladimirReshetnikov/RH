import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUnityRealBand

/-! Explicit rational coordinates for transfers between principal
Taylor charts near the real interval from one half to one. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealChartCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add code re im normSq normSq_eval scale eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_refl re_add im_add re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (represents_congr represents_rescale qadd_represents ofGaussian_represents)
open GaussianRationalMetric (bounded distanceBounded qsub_represents bounded_of_same_denominator)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (norm_from_distance_same distance_radius_mono)
open GaussianDominantPairAlgebra (radiusNumerator radius_represents radius_bounded)
open GaussianRationalReciprocal (bound_congr)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (ordinate coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open QuarticTaylorCoefficientProgram (anchor)
open PrincipalPoleOrdinateFloor (height)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open PrincipalMeanFreeTable (natural_radius)
open GaussianRationalNaturalScale (naturalPoint)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Use the ordinate supplied to the raw evaluator and a common
physical denominator; no reduced fraction hypothesis is needed. -/
theorem vertical (J a b u v : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (centeredQuery J a b u v b) (centeredVertex J b zero a zero) (height u v) b := by
  let A := anchor J
  let G := add (radiusNumerator a) (ComplexPhase.numerator u v)
  let U := scale b (radiusNumerator A)
  let X := GaussianRootAlgebra.sub G U
  let V := vertexNumerator J b zero a zero
  let Y := GaussianRootAlgebra.sub X V
  have g := qadd_represents (weightCoordinate a b) (ordinate u v b) _ _ b hb
    (radius_represents a b hb) (ofGaussian_represents (ComplexPhase.numerator u v) b hb)
  have pre : Γ ⊢[PRAAx] GaussianRationalHorner.represents (naturalPoint A) U b :=
    represents_congr (natural_radius A).eqSymm (equal_refl _) (one_mul _)
      (represents_rescale _ _ _ _ (radius_represents A one (le_refl one)))
  have x := qsub_represents (coordinate a b u v b) (naturalPoint A) G U b hb g pre
  have y := qsub_represents (centeredQuery J a b u v b) (centeredVertex J b zero a zero) X V b hb x
    (centered_vertex_represents J b zero a zero hb)
  have real : ZT.toZ Γ (re Y) = 0 := by
    rw [re_sub,re_sub,re_add,re_scale]
    dsimp only [V,vertexNumerator,radiusNumerator,ComplexPhase.numerator]
    rw [eval_re_code,eval_re_code,eval_re_code,eval_re_code]
    simp only [ZT.toZ,ZT.ofNat,A]
    ipra_simps
    ring
  have imag : ZT.toZ Γ (im Y) = ZT.toZ Γ (⟨u,v⟩ : ZT n) := by
    rw [im_sub,im_sub,im_add,im_scale]
    dsimp only [V,vertexNumerator,radiusNumerator,ComplexPhase.numerator]
    rw [eval_im_code,eval_im_code,eval_im_code,eval_im_code]
    simp only [ZT.toZ,ZT.ofNat]
    ipra_simps
    ring
  have eq : Γ ⊢[PRAAx] normSq Y ≐ height u v*height u v := by
    apply deriveNat
    dsimp only [height]
    rw [normSq_eval (Γ := Γ) Y,zabs_sq (⟨u,v⟩ : ZT n),real,imag]
    ring
  exact bounded_of_same_denominator hb y (le_congr eq.eqSymm (.eqRefl _) (le_refl _))

/-- A displacement of at most 1/8 fits the same quarter-unit
interior on every principal chart containing the real segment. -/
theorem admitted (J a b u v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (right : Γ ⊢[PRAAx] le a b)
    (near : Γ ⊢[PRAAx] le (num 8*height u v) b) :
    Γ ⊢[PRAAx] bounded (centeredQuery J a b u v b)
      (NonprincipalTaylorWideWeight.radiusNumeratorAt 3 (succ (succ (RetainedTaylorWideCutoffTail.reducedAnchor J)))) (num 4) := by
  let A := anchor J
  let Y := height u v
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ _
  have h4 : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ _
  have center := CountedDiskPrincipalRealCoordinates.half_gap J a b hb half right
  have small := distance_radius_mono _ _ Y b one (num 8) hb h8
    (le_congr (mul_comm _ _) (one_mul _).eqSymm near) (vertical J a b u v hb)
  have within := norm_from_distance_same h8 small center
  have e := natEq (eq_add_of_le (le_trans (le_of_eq_add (d := num 4) (by ipra_ring) : Γ ⊢[PRAAx] le (num 4) (num 8))
    (le_congr (Common.mul_one_right (num 8)) (.eqRefl _) (mul_le_mul_left (num 8) (QuarticTaylorBudgets.anchor_positive J)))))
  have f := natEq (eq_add_of_le (le_trans h4 (le_congr (Common.mul_one_right (num 4)) (.eqRefl _)
    (mul_le_mul_left (num 4) (QuarticTaylorBudgets.anchor_positive J)))))
  have fit : Γ ⊢[PRAAx] le ((one+monus (num 8*A) (num 4))*num 4) (monus (num 4*A) one*num 8) := by
    dsimp only [A]
    ipra_le 4 using linear_combination 4*e-8*f
  exact bound_congr (.eqRefl _) (PrincipalTaylorActiveAgreement.quarter_numerator J) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ h8 h4 fit within)

/-- The physical coordinate and its imaginary phase coefficient both
fit the original chart anchor for |Im(s)|≤1 and Re(s)≤1. -/
theorem coordinate_bounds (J a b u v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (right : Γ ⊢[PRAAx] le a b) (near : Γ ⊢[PRAAx] le (height u v) b) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v b) (anchor J) one ⋏ bounded (coordinate a b u v b) (anchor J) one := by
  let Y := ComplexPhase.numerator u v
  have sq : Γ ⊢[PRAAx] normSq Y ≐ height u v*height u v := by
    apply deriveNat
    dsimp only [height, Y, ComplexPhase.numerator]
    rw [ComplexLogarithmRemainder.normSq_code (Γ := Γ),zabs_sq (⟨u,v⟩ : ZT n)]
    dsimp only [ZT.toZ,ZT.ofNat]
    ipra_simps
    ring
  have y := bounded_of_same_denominator hb (ofGaussian_represents Y b hb)
    (le_congr sq.eqSymm (.eqRefl _) (le_refl _))
  have cy := bounded_radius_mono _ _ _ one one hb (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm near) y
  have cx := bounded_radius_mono _ _ _ one one hb (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm right) (radius_bounded a b hb)
  have hA : Γ ⊢[PRAAx] le (one+one) (anchor J) := le_congr (by ipra_ring)
    (RetainedTaylorWideCutoffTail.anchor_decomposition J).eqSymm
    (le_add_left two (succ (RetainedTaylorWideCutoffTail.reducedAnchor J)))
  have both := GaussianRationalPowerDifference.bounded_sum_one cx cy
  have norm := bounded_radius_mono _ _ _ (anchor J) one (le_refl one) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm hA) both
  exact .andI (CountedDiskPrincipalBoundaryPhase.phase_bound_from_coordinate a b u v (anchor J) hb norm) norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealChartCoordinates
