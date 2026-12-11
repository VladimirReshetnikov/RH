import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourRH
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportQuery

/-! Locate the three exceptional real points in the physical chart.
For a rectangle with positive height and left edge strictly between
zero and one, zero is outside, one is strictly inside, and every β
strictly to the left of the cut has crossing bit zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourChartPoles

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code re im eval_re_code eval_im_code)
open GaussianRationalHorner (ofGaussian_represents represents_congr)
open GaussianRationalL1 (rawDen raw_den_positive rawGaussian raw_represents)
open GaussianRootAlgebra (equal_refl)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative strictInterior)
open RetainedRectangleRootSelection (crossingBit crossing_bit_cases crossing_bit_iff)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)
open private scalar_cross from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportQuery

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pole (J C E : PTm n) := centered J C E zero zero

theorem coordinates (J C E r : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (eq : Γ ⊢[PRAAx] r ≐ pole J C E) :
    Γ ⊢[PRAAx] (E*realPositive J r ≐ E*realNegative r+rawDen r*C) ⋏
      (E*imagPositive r ≐ E*imagNegative r) := by
  let A := code (⟨C,E*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)
  have rep := represents_congr eq.eqSymm (equal_refl A) (.eqRefl _) (ofGaussian_represents A E hE)
  have raw := raw_represents (Γ := Γ) r
  refine .andI ?_ ?_
  · have h := ZT.toZ_eq (scalar_cross (fstT r) E (rawDen r) (re A) (re (rawGaussian r))
      rep.andE₁ raw.andE₁)
    apply deriveNat
    simp only [realPositive,realNegative,A,ZT.toZ_mul,ZT.toZ_ofNat,eval_re_code] at h ⊢
    simp only [ZT.toZ] at h
    ipra_simps
    linear_combination h
  · have h := ZT.toZ_eq (scalar_cross (sndT r) E (rawDen r) (im A) (im (rawGaussian r))
      rep.andE₂ raw.andE₂)
    apply deriveNat
    simp only [imagPositive,imagNegative,A,ZT.toZ_mul,ZT.toZ_ofNat,eval_im_code] at h ⊢
    simp only [ZT.toZ] at h
    ipra_simps
    linear_combination h

theorem exterior (J S X U C E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (left : Γ ⊢[PRAAx] lt (S*C) (X*E)) :
    Γ ⊢[PRAAx] crossingBit J S X U (pole J C E) ≐ zero := by
  let r := pole J C E
  have er := (coordinates J C E r hE (.eqRefl _)).andE₁
  have hd := raw_den_positive (Γ := Γ) r
  have a := mul_le_mul_left (rawDen r) left
  have b := congrMul (.eqRefl S) er
  ipra_cases crossing_bit_cases J S X U r as [miss,hit] with [a,b,hd]
  · exact miss
  · have h : _ ⊢[PRAAx] le (X*rawDen r+S*realNegative r) (S*realPositive J r) :=
      ((crossing_bit_iff J S X U r).iffMp hit).andE₁
    exact .botE _ (le_lt_absurd _ (mul_le_mul_left E h) (by ipra_le! with [a,b,hd]))

theorem origin (J S X U : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] crossingBit J S X U (chartOrigin J) ≐ zero :=
  exterior J S X U zero one (le_refl _) (by ipra_le! with [hX])

theorem unit_point (J S X U : PTm n) (hX : Γ ⊢[PRAAx] lt X S) (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] strictInterior J S X U (chartOne (chartOrigin J)) := by
  let r := chartOne (chartOrigin J)
  have eq : Γ ⊢[PRAAx] r ≐ pole J one one := by
    ipra_gauss_eq using [r,chartOne,chartOrigin,pole,centered]
  ipra_rcases coordinates J one one r (le_refl _) eq as ⟨er,ei⟩
  have hd := raw_den_positive (Γ := Γ) r
  have a := congrMul (.eqRefl S) er
  have b := congrMul (.eqRefl S) ei
  have c := mul_le_mul_left (rawDen r) hX
  have d := Common.one_le_mul _ _ hU hd
  exact .andI (by ipra_le! with [a,c,hd]) (.andI (by ipra_le! with [er,hd])
    (.andI (by ipra_le! with [b,d]) (by ipra_le! with [b,d])))

#print axioms coordinates
#print axioms exterior
#print axioms origin
#print axioms unit_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourChartPoles
