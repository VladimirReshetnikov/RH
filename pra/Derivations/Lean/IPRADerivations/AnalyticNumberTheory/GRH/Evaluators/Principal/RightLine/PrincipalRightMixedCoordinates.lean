import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUnitPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedPhaseOrdinateRecoding

/-! Coordinate identities for right-strip queries with independent real and ordinate denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightMixedCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDeterminantSignTransport (negative_involution)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open GaussianInverseBinomialRows (negative_congr)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianRationalHorner (canonical ofGaussian_canonical positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded qnegative qsub qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open PrincipalPoleContourGuards (pole)
open PrincipalRawRightStripReport (pole_multiplier_lower)
open PrincipalRightRawDifference (adjacent_increment)
open PrincipalRightUnitPrefix (pole_difference)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap centered_vertex_three_eighths_gap)
open PrincipalTaylorCommonCutoff (report_integral_radius_at)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterWeightedPhaseAgreement (ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedPhaseOrdinateRecoding (coefficient_scaled)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A mixed query is the same point as the query on the product-denominator grid. -/
theorem mixed_query_eq_vertex (J S H j a T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] centeredQuery J a T j (S*H) S ≐ centeredVertex J (S*T) H (a*S) (j*T) := by
  have hST := positive_product S T hS hT
  have realPart : Γ ⊢[PRAAx] radiusPoint a T ≐ radiusPoint (a*S) (S*T) :=
    ((radius_rescale a T S hT hS).eqSymm).eqTrans (radius_congr (.eqRefl _) (mul_comm T S))
  let u := ordinate j (S*H) S
  let v := ordinate (j*T) ((S*H)*T) (S*T)
  have phase : Γ ⊢[PRAAx] qnegative u ≐ qnegative v := coefficient_scaled j (S*H) S T hS hT
  have hu : Γ ⊢[PRAAx] canonical u := ofGaussian_canonical _ _ hS
  have hv : Γ ⊢[PRAAx] canonical v := ofGaussian_canonical _ _ hST
  have ordinatePart : Γ ⊢[PRAAx] u ≐ ordinate (j*T) ((S*T)*H) (S*T) := by
    have order : Γ ⊢[PRAAx] v ≐ ordinate (j*T) ((S*T)*H) (S*T) := by
      dsimp only [v]
      ipra_congr (ordinate (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl _,(by ipra_ring),.eqRefl _] using [ordinate,ComplexPhase.subst_numerator]
    exact ((negative_involution u hu).eqSymm.eqTrans (negative_congr phase)).eqTrans
      ((negative_involution v hv).eqTrans order)
  exact (qsub_congr (qadd_congr realPart ordinatePart) (.eqRefl (naturalPoint (anchor J)))).eqTrans
    (query_eq_vertex J (S*T) H (a*S) (j*T) hST)

/-- The mixed real anchor has the original physical right-edge ordinate. -/
theorem mixed_query_at_right (J S H j T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] centeredQuery J (two*T) T j (S*H) S ≐ centeredVertex J S H (two*S) j := by
  have realPart := (radius_rescale two one T (le_refl one) hT).eqTrans
    (radius_rescale two one S (le_refl one) hS).eqSymm
  have realCode : Γ ⊢[PRAAx] radiusPoint (two*T) T ≐ radiusPoint (two*S) S :=
    (radius_congr (.eqRefl _) (one_mul T).eqSymm).eqTrans
      (realPart.eqTrans (radius_congr (.eqRefl _) (one_mul S)))
  exact (qsub_congr (qadd_congr realCode (.eqRefl (ordinate j (S*H) S)))
    (.eqRefl (naturalPoint (anchor J)))).eqTrans (query_eq_vertex J S H (two*S) j hS)

private theorem mixed_increment_real (J a T tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] qsub (centeredQuery J (succ a) T tpos tneg den) (centeredQuery J a T tpos tneg den) ≐
      qsub (radiusPoint (succ a) T) (radiusPoint a T) :=
  (sum_difference_cancel_right _ _ (qnegative (naturalPoint (anchor J)))).eqTrans
    (sum_difference_cancel_right _ _ (ordinate tpos tneg den))

theorem mixed_query_increment (J a T tpos tneg den : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] qsub (centeredQuery J (succ a) T tpos tneg den) (centeredQuery J a T tpos tneg den) ≐
      radiusPoint one T := by
  let b := T*zero
  have realStep := (mixed_increment_real J a T zero b T).eqSymm.eqTrans
    ((qsub_congr (query_eq_vertex J T zero (succ a) zero hT)
      (query_eq_vertex J T zero a zero hT)).eqTrans (adjacent_increment J T zero a zero hT))
  exact (mixed_increment_real J a T tpos tneg den).eqTrans realStep

/-- Usual right-strip margins apply to mixed queries on the physical ordinate grid. -/
theorem mixed_query_strip (J S H j a T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le (two*T) a) (ha' : Γ ⊢[PRAAx] le a (num 4*T))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let z := centeredQuery J a T j (S*H) S
    Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4) ⋏
      bounded z (monus (num 8*anchor J) (num 3)) (num 8) ⋏
      bounded z (anchor J) one ⋏ lower (qsub z (pole J)) one one := by
  intro z
  let B := S*T
  let i := a*S
  let r := j*T
  let v := centeredVertex J B H i r
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hS hT
  have hleft : Γ ⊢[PRAAx] le (two*B) i :=
    le_congr (by dsimp only [B]; ipra_ring) (.eqRefl _) (mul_le_mul_right S ha)
  have hright : Γ ⊢[PRAAx] le i (num 4*B) :=
    le_congr (.eqRefl _) (by dsimp only [B]; ipra_ring) (mul_le_mul_right S ha')
  have hl : Γ ⊢[PRAAx] le B (two*i) :=
    le_trans (le_add_right B B) (le_trans (le_congr (by ipra_ring) (.eqRefl _) hleft)
      (le_of_eq_add (d := i) (by ipra_ring)))
  have hr : Γ ⊢[PRAAx] le r (two*(H*B)) :=
    le_congr (.eqRefl _) (by dsimp only [B]; ipra_ring) (mul_le_mul_right T hj)
  have eq : Γ ⊢[PRAAx] z ≐ v := mixed_query_eq_vertex J S H j a T hS hT
  have hQuarter := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (centered_vertex_quarter_gap J B H i r hB hl hright hr hH)
  have hEighth := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (centered_vertex_three_eighths_gap J B H i r hB hl hright hr hH)
  have poleEq := (pole_difference J v).eqSymm.eqTrans (qsub_congr eq.eqSymm (.eqRefl _))
  exact .andI hQuarter (.andI hEighth
    (.andI (report_integral_radius_at 3 J z (bound_congr (.eqRefl _) (quarter_numerator J) (.eqRefl _) hQuarter))
      (lower_congr poleEq (.eqRefl _) (.eqRefl _) (pole_multiplier_lower J B H i r hB hleft))))

theorem mixed_query_canonical (J a T tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] canonical (centeredQuery J a T tpos tneg den) := qsub_canonical _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightMixedCoordinates
