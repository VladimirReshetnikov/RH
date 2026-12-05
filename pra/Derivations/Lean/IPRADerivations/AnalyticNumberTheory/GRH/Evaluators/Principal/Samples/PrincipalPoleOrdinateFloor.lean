import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalDyadicPoleCorrection

/-! The vertical coordinate gives an independent lower bound on the literal
regularizing factor. At a nonzero grid ordinate this bound survives every
horizontal refinement, including at real part one. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleOrdinateFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq zabs_congr zabs_scale)
open ComplexLogarithmRemainder (normSq normSq_eval eval_re_code eval_im_code)
open GaussianRootAlgebra (re_sub im_sub re_add im_add sub)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_one radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalHorner (represents qadd_represents ofGaussian_represents qadd_canonical)
open GaussianRationalMetric (qsub qsub_represents)
open GaussianRationalSyntheticDivision (qone qsub_congr qadd_sub_cancel)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open PrincipalMeanFreePrefix (regularizingFactor)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Absolute value of the signed integer grid ordinate. -/
def height (tp tn : PTm n) := zabs (⟨tp,tn⟩ : ZT n)

theorem height_positive (u v : PTm n) (h : Γ ⊢[PRAAx] neg (u ≐ v)) :
    Γ ⊢[PRAAx] le one (height u v) := by
  refine (lt_or_le u v).orE ?_ ?_
  · exact le_trans (Common.one_le_monus_of_lt u v Prf.hyp0) (le_add_left _ _)
  · refine (lt_or_eq_of_le (Prf.hyp0 : le v u :: Γ ⊢[PRAAx] le v u)).orE ?_ ?_
    · exact le_trans (Common.one_le_monus_of_lt v u Prf.hyp0) (le_add_right _ _)
    · exact .botE _ (.impE h.wk.wk Prf.hyp0.eqSymm)

/-- On the common denominator, the pole multiplier has norm at least the
full absolute imaginary coordinate, for every real numerator. -/
theorem ordinate_floor (J a b tp tn : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lower (regularizingFactor (anchor J) (centeredQuery J a b tp tn b)) (height tp tn) b := by
  let C := coordinate a b tp tn b
  let F := regularizingFactor (anchor J) (centeredQuery J a b tp tn b)
  let U := ComplexPhase.numerator tp tn
  let N := ComplexLogarithmRemainder.add (radiusNumerator a) U
  let V := sub N (radiusNumerator b)
  have oneAt : Γ ⊢[PRAAx] qone ≐ radiusPoint b b :=
    (radius_one (Γ := Γ)).eqSymm.eqTrans ((radius_rescale one one b (le_refl one) hb).eqSymm.eqTrans
      (radius_congr (one_mul b) (one_mul b)))
  have rep := qsub_represents C (radiusPoint b b) N (radiusNumerator b) b hb
    (qadd_represents _ _ _ _ b hb (radius_represents a b hb) (ofGaussian_represents U b hb)) (radius_represents b b hb)
  have chart := PrincipalRawWeightDefect.chart_coordinate (Γ := Γ) (anchor J) a b tp tn b _
    (QuarticTaylorBudgets.anchor_positive J) (.eqRefl (centeredQuery J a b tp tn b))
  have point : Γ ⊢[PRAAx] F ≐ qsub C (radiusPoint b b) :=
    (qadd_sub_cancel qone F (qadd_canonical _ _)).eqSymm.eqTrans
      (qsub_congr ((GaussianReciprocalHorner.qadd_commutative qone F).eqTrans chart) oneAt)
  let X := height a b
  let Y := height tp tn
  have norm : Γ ⊢[PRAAx] normSq V ≐ X*X+Y*Y := by
    apply deriveNat
    rw [normSq_eval (Γ := Γ) V,Q.mk_add,map_add]
    dsimp only [X,Y,height]
    rw [zabs_sq (⟨a,b⟩ : ZT n),zabs_sq (⟨tp,tn⟩ : ZT n)]
    dsimp only [V,N]
    rw [re_sub,im_sub,re_add,im_add]
    simp only [U,radiusNumerator,ComplexPhase.numerator,eval_re_code,eval_im_code]
    simp only [ZT.toZ,ZT.ofNat,Q.mk_zero,map_zero]
    ring
  have square := le_congr (.eqRefl (Y*Y)) norm.eqSymm (le_add_left (Y*Y) (X*X))
  exact lower_congr point.eqSymm (.eqRefl _) (.eqRefl _)
    (lower_from_representation _ V b Y b hb hb rep
      (le_congr (mul_comm (b*b) (Y*Y)) (.eqRefl _) (mul_le_mul_left (b*b) square)))

/-- If the original ordinate has magnitude at least 1/R, the same floor
holds on every horizontal refinement. R need not depend on the mesh. -/
theorem refined_floor_at (J i S H j E R : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hE : Γ ⊢[PRAAx] le one E) (hR : Γ ⊢[PRAAx] le one R)
    (hn : Γ ⊢[PRAAx] le S (R*height j (S*H))) :
    let T := S*E
    Γ ⊢[PRAAx] lower (regularizingFactor (anchor J) (centeredQuery J i T (j*E) (T*H) T)) one R := by
  intro T
  have hT := GaussianRationalHorner.positive_product _ _ hS hE
  have scale : Γ ⊢[PRAAx] height (j*E) (T*H) ≐ E*height j (S*H) :=
    (zabs_congr (v := ZT.ofNat E*(⟨j,S*H⟩ : ZT n)) (by
      rw [ZT.toZ_mul,ZT.toZ_ofNat]
      dsimp only [T,ZT.toZ]
      ipra_simps
      ring)).eqTrans (zabs_scale _ _)
  have perm : Γ ⊢[PRAAx] (R*height j (S*H))*E ≐ (E*height j (S*H))*R := by ipra_ring
  have pay : Γ ⊢[PRAAx] le (one*T) (height (j*E) (T*H)*R) :=
    le_congr (by dsimp only [T]; ipra_ring)
      (perm.eqTrans (congrMul scale.eqSymm (.eqRefl R))) (mul_le_mul_right E hn)
  exact PrincipalRawPoleSample.lower_weaken _ one R _ T hR hT pay
    (ordinate_floor J i T (j*E) (T*H) hT)

/-- Every nonzero original mesh ordinate has magnitude at least 1/S. -/
theorem refined_floor (J i S H j E : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hE : Γ ⊢[PRAAx] le one E) (hn : Γ ⊢[PRAAx] le one (height j (S*H))) :
    let T := S*E
    Γ ⊢[PRAAx] lower (regularizingFactor (anchor J) (centeredQuery J i T (j*E) (T*H) T)) one S :=
  refined_floor_at J i S H j E S hS hE hS
    (le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hn))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleOrdinateFloor
