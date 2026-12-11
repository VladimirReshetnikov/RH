import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRoundedReport

/-! A closed report rectangle, including its right side, is covered by
the selected grid. Recode an arbitrary input point at its raw denominator
so that no canonicality assumption on a root list is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaClosedReport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GridCoverNearest (abscissa_bounds abscissa_half floor_range gridAbscissa gridUp gridDown nearest
  nearest_canonical ordinate_close)
open GridCoverVertex (signedVertex signed_vertex_canonical signed_distance signed_raw_distance
  signed_position signed_position_of_difference)
open PrincipalRightGridFormula (denominatorT firstT)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open TwistAuditCertificate (passNet)
open TwistAuditTransfer (passRows subst_passRows)
open TwistThetaOrdinaryReportGrid (points)
open TwistThetaOrdinaryReportNet (pass_rows_at_vertex)
open TwistThetaOrdinaryReportSchedule (report_mesh_bounds)
open TwistThetaOrdinaryRoundedReport (roundedRow halfDenominator denominator_twice)

open private rounded_column signed_row half_positive from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRoundedReport

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recoded (J z : PTm n) : PTm n :=
  signedVertex J (rawDen z) (rootAbscissa J z) (imagPositive z) (imagNegative z)

def position (J z : PTm n) : Fm PTm n :=
  bounded z (monus (num 40*anchor J) (num 39)+num 20) (num 40)

/-- The floor rounds strictly up. A point on the line two therefore
needs one additional column, still inside the stored rectangle. -/
private theorem right_column (J S z : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (right : Γ ⊢[PRAAx] le (rootAbscissa J z) (two*rawDen z)) :
    Γ ⊢[PRAAx] le (gridAbscissa J S z) (num 4*S) := by
  let D := rawDen z
  apply Common.mul_cancel_le (raw_den_positive z)
  have h := (abscissa_bounds (Γ := Γ) J S z).andE₂
  ipra_le! with [h, mul_le_mul_left S right, mul_le_mul_left D hS] using [D]

/-- Both points are canonical and in the disk for uniform nonprincipal
caps. The pass certificate is read at the exact nearest table address. -/
theorem cover (q d Q J L H R ks B z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hR : Γ ⊢[PRAAx] le one R)
    (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen z+(num 16*L)*realNegative z)
      ((num 16*L)*realPositive J z))
    (right : Γ ⊢[PRAAx] le (realPositive J z) (two*rawDen z+realNegative z))
    (up : Γ ⊢[PRAAx] le (imagPositive z) (rawDen z*H+imagNegative z))
    (down : Γ ⊢[PRAAx] le (imagNegative z) (rawDen z*H+imagPositive z)) :
    let S := denominatorT Q L H R
    let y := recoded J z
    let w := nearest J S z
    let Dn := halfDenominator Q L H R
    (Γ ⊢[PRAAx] passNet q d J ks (points J S H (firstT Q L H R)) B) →
    (Γ ⊢[PRAAx] canonical y ⋏ position J y ⋏ distanceBounded y z zero one ⋏
      canonical w ⋏ position J w ⋏ le one Dn ⋏ distanceBounded w y one Dn ⋏ passRows q d J ks w B) := by
  intro S y w Dn passes
  let D := rawDen z
  let x := rootAbscissa J z
  let i := gridAbscissa J S z
  let j := roundedRow S H z
  let p := imagPositive z
  let b := imagNegative z
  have hD := raw_den_positive (Γ := Γ) z
  have hS := (report_mesh_bounds Q L H R hQ hL hR).andE₁
  have hDn := half_positive Q L H R hQ hL hR
  have cost : Γ ⊢[PRAAx] le one (num 16*L) := by ipra_pos with [hL]
  have order : Γ ⊢[PRAAx] le (realNegative z) (realPositive J z) :=
    Common.mul_cancel_le cost (le_trans (le_add_left _ _) cut)
  have half : Γ ⊢[PRAAx] le (D+two*realNegative z) (two*realPositive J z) := by
    apply Common.mul_cancel_le cost
    ipra_le 2*sl cut + 2*sl (zero_le D)
  have eq : Γ ⊢[PRAAx] realPositive J z ≐ realNegative z+x := eq_add_of_le order
  have xl : Γ ⊢[PRAAx] le D (two*x) := by ipra_le sl half with -2*natEq eq
  have xr : Γ ⊢[PRAAx] le x (two*D) := by ipra_le sl right with natEq eq
  have yPos : Γ ⊢[PRAAx] position J y :=
    signed_position_of_difference J D x p b hD xl (le_trans xr (mul_le_mul_right D (by ipra_le!)))
      (le_trans up (add_le_add_right b (le_congr (mul_comm H D) (.eqRefl _) (mul_le_mul_right D hH))))
      (le_trans down (add_le_add_right p (le_congr (mul_comm H D) (.eqRefl _) (mul_le_mul_right D hH))))
  have lo := rounded_column Q L H R J z hL order cut
  have hi := right_column J S z hS xr
  ipra_rcases signed_row J S H z hS up down as ⟨height, read⟩
  have vertex := pass_rows_at_vertex d J ks S H (firstT Q L H R) B i j lo hi height passes
  have atNearest : Γ ⊢[PRAAx] passRows q d J ks w B := by
    ipra_transport vertex with [read.eqSymm] using [subst_passRows]
  have wPos : Γ ⊢[PRAAx] position J w :=
    signed_position J S i (gridUp S z) (gridDown S z) hS (abscissa_half J S z order half) hi
      (le_trans (floor_range S p b D H hD up) (mul_le_mul_right S hH))
      (le_trans (floor_range S b p D H hD down) (mul_le_mul_right S hH))
  ipra_rcases abscissa_bounds J S z as ⟨lower, upper⟩
  ipra_rcases ordinate_close S p b D hD as ⟨top, bottom⟩
  have near := signed_distance J D S x p b i (gridUp S z) (gridDown S z) hD hS
    (le_of_lt lower) upper top bottom
  have fit : Γ ⊢[PRAAx] le (two*Dn) (one*S) :=
    le_congr (denominator_twice Q L H R) (one_mul S).eqSymm (le_refl S)
  have paid := distance_radius_mono w y two S one Dn hS hDn fit (distance_symmetric _ _ _ _ hS near)
  exact .andI (signed_vertex_canonical _ _ _ _ _ hD) (.andI yPos (.andI (signed_raw_distance J z order)
    (.andI (nearest_canonical J S z hS) (.andI wPos (.andI hDn (.andI paid atNearest))))))

#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaClosedReport
