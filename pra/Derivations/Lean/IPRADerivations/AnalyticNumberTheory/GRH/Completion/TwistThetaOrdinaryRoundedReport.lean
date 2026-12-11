import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverNearest
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportVertexAgreement

/-! Read the rounded point in the exact signed report rectangle and pay
its distance at the denominator used by finite Taylor row transfer. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRoundedReport

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (canonical canonical_pair canonical_unique represents_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootAlgebra (equal_of_values)
open GridCoverNearest (abscissa_bounds abscissa_right floor_range gridAbscissa gridUp gridDown
  nearest nearest_canonical nearest_distance)
open GridCoverVertex (signedNumerator signed_vertex_represents)
open PrincipalRightGridFormula (denominatorT firstT)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents centered_vertex_inner_disk)
open TwistThetaOrdinaryReportSchedule (report_mesh_bounds report_mesh_gain)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

def roundedRow (S H z : PTm n) : PTm n := monus (S*H+gridUp S z) (gridDown S z)

def halfDenominator (Q L H B : PTm n) : PTm n := firstT Q zero H B*(num 8*L)

theorem denominator_twice (Q L H B : PTm n) :
    Γ ⊢[PRAAx] denominatorT Q L H B ≐ two*halfDenominator Q L H B := by
  unfold denominatorT halfDenominator firstT
  ipra_ring

private theorem half_positive (Q L H B : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (halfDenominator Q L H B) := by
  change Γ ⊢[PRAAx] le one ((num 8*B*(num 262144*Q*pw (H+num 14) two))*(num 8*zero+one)*(num 8*L))
  ipra_pos with [hq,hL,hB]

private theorem rounded_column (Q L H B J z : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (order : Γ ⊢[PRAAx] le (realNegative z) (realPositive J z))
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z)) :
    let S := denominatorT Q L H B
    Γ ⊢[PRAAx] le (firstT Q L H B) (gridAbscissa J S z) := by
  intro S
  let D := rawDen z
  let I := firstT Q L H B
  let X := rootAbscissa J z
  have edge : Γ ⊢[PRAAx] (num 16*L)*I ≐ (num 8*L+one)*S := by
    unfold I S firstT denominatorT
    ipra_ring
  have e := natEq edge
  have x : 𝔞 (realPositive J z) = 𝔞 (realNegative z)+𝔞 (rootAbscissa J z) := by
    simpa only [LeanProofs.IPRA.Q.mk_add,map_add,rootAbscissa] using natEq (eq_add_of_le order)
  have scaled : Γ ⊢[PRAAx] le ((num 16*L)*(D*I)) ((num 16*L)*(S*X)) := by
    ipra_le 𝔞 S*sl cut using
      linear_combination -(𝔞 (rawDen z))*e-(𝔞 S)*(16*𝔞 L)*x
  have cancel : Γ ⊢[PRAAx] le one (num 16*L) := by ipra_pos with [hL]
  have left : Γ ⊢[PRAAx] le (D*I) (S*X) := Common.mul_cancel_le cancel scaled
  exact Common.mul_cancel_le (raw_den_positive z) (le_trans left (le_of_lt (abscissa_bounds J S z).andE₁))

private theorem signed_row (J S H z : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (up : Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z))
    (down : Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) :
    let I := gridAbscissa J S z
    let j := roundedRow S H z
    Γ ⊢[PRAAx] le j (two*(S*H)) ⋏ (nearest J S z ≐ centeredVertex J S H I j) := by
  intro I j
  let P := gridUp S z
  let N := gridDown S z
  let W := centeredVertex J S H I j
  have hD := raw_den_positive (Γ := Γ) z
  have hP : Γ ⊢[PRAAx] le P (S*H) :=
    le_congr (.eqRefl _) (mul_comm H S) (floor_range S (imagPositive z) (imagNegative z) (rawDen z) H hD up)
  have hN : Γ ⊢[PRAAx] le N (S*H) :=
    le_congr (.eqRefl _) (mul_comm H S) (floor_range S (imagNegative z) (imagPositive z) (rawDen z) H hD down)
  have pos := le_trans hN (le_add_right (S*H) P)
  have read : Γ ⊢[PRAAx] S*H+P ≐ N+j := eq_add_of_le pos
  have size : Γ ⊢[PRAAx] le j (two*(S*H)) :=
    le_trans (Common.monus_le_self _ _) (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (S*H) hP))
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (signedNumerator J S I P N) (vertexNumerator J S H I j) := by
    apply equal_of_values
    · simp only [signedNumerator,vertexNumerator,eval_re_code]
    · simp only [signedNumerator,vertexNumerator,eval_im_code]
      simp only [ZT.toZ]
      have exactRow := natEq read
      ipra_simps
      linear_combination exactRow
  have hc : Γ ⊢[PRAAx] canonical W :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have readback := canonical_unique (nearest J S z) W (vertexNumerator J S H I j) S
    (nearest_canonical J S z hS) hc hS
    (represents_congr (.eqRefl _) same (.eqRefl _) (signed_vertex_represents J S I P N hS))
    (centered_vertex_represents J S H I j hS)
  exact .andI size readback

/-- The actual rounded vertex stays on the report mesh and has the
metric and inner-disk guards of native finite table transfer. -/
theorem rounded_report_vertex (Q L H B J z : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hz : Γ ⊢[PRAAx] canonical z)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z))
    (right : Γ ⊢[PRAAx] lt (realPositive J z) (two*rawDen z+realNegative z))
    (up : Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z))
    (down : Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) :
    let S := denominatorT Q L H B
    let I := gridAbscissa J S z
    let j := roundedRow S H z
    let w := centeredVertex J S H I j
    let Dn := halfDenominator Q L H B
    Γ ⊢[PRAAx] le (firstT Q L H B) I ⋏ le I (num 4*S) ⋏ le j (two*(S*H)) ⋏
      canonical w ⋏ bounded w (innerNumerator J) (num 128) ⋏ le one Dn ⋏ distanceBounded w z one Dn := by
  intro S I j w Dn
  have hS := (report_mesh_bounds Q L H B hq hL hB).andE₁
  have cost : Γ ⊢[PRAAx] le one (num 16*L) := by ipra_pos with [hL]
  have order : Γ ⊢[PRAAx] le (realNegative z) (realPositive J z) :=
    Common.mul_cancel_le cost (le_trans (le_add_left _ _) cut)
  have lo := rounded_column Q L H B J z hL order cut
  have four : Γ ⊢[PRAAx] le two (num 4 : PTm n) := by ipra_le!
  have hi := le_trans (abscissa_right J S z hS order right) (mul_le_mul_right S four)
  ipra_rcases signed_row J S H z hS up down as ⟨hj,read⟩
  have hc : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have half := (report_mesh_gain Q L H B (num 144*L) I lo (le_refl _)).andE₁
  have leftDisk : Γ ⊢[PRAAx] le S (num 32*I) := le_trans half (mul_le_mul_right I (by ipra_le!))
  have jdisk := le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj
  have disk := equivalent_inner_radius J w (centered_vertex_inner_disk J S H I j hS leftDisk hi jdisk hH)
  have hDn := half_positive Q L H B hq hL hB
  have meet : Γ ⊢[PRAAx] le (two*Dn) (one*S) :=
    le_congr (denominator_twice Q L H B) (one_mul S).eqSymm (le_refl S)
  have near := distance_radius_mono _ _ _ _ one Dn hS hDn meet
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_symmetric _ _ _ _ hS (nearest_distance J S z hz hS order)))
  exact .andI lo (.andI hi (.andI hj (.andI hc (.andI disk (.andI hDn near)))))

#print axioms rounded_report_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRoundedReport
