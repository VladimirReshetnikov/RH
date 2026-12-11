import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrincipalCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCoverLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsRegion

/-! A principal root of the modulus-one split forces a positive
contour count for the principal split at 18480. The two polynomials
need only share a length parameter and a chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTowerCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ContourCountContradiction (lower_bounded_absurd)
open CountedDiskPrincipalRemainderUpperTransfer (reserve_at_report)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CutTransferCoverLower (covered_table_lower_at_reserve mesh_of_length)
open CutTransferCut (apart_of_high_cut)
open CutTransferNear (interior_coordinates)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GaussianRootSchedule (binaryLength binary_length_correct)
open HighStageRootsRegion (point_bounds)
open HighStageRootsSmall (root_small_tower stage_readback size_of_length)
open OneSidedReportScaleTerms (reportJT)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage)
open RetainedAxisReportPrecision (size)
open RetainedInteriorKernelCoordinates (rootAbscissa centered_root_coordinates)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedRectangleRootSelection (crossingCount)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open RHContourPrincipalCut (high_cut_of_zero)
open RHLevelTowerBudget (costCap cost_cap_positive stage_mono)
open RHLevelTowerChain (towerLevel tower_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gapBits (T : PTm n) := binaryLength (num 128*T)

def marginDen (J T : PTm n) :=
  unit (majorantBits towerLevel J*(num 13+num 11*succ (gapBits T)))

def cost (J : PTm n) := num 4779*costCap towerLevel J

/-- The lower bound for the shared length is independent of the prime
and of both contour lists. -/
def minimumLength (J T : PTm n) := T+num 8+cost J*(two*marginDen J T)

theorem reserve (y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    Γ ⊢[PRAAx] le (num 89) (majorantBits towerLevel (reportJT one y)) := by
  let J := reportJT one y
  exact le_trans (reserve_at_report one y (le_refl one) hy)
    (binary_length_le_of_unit (size one J) (majorantBits towerLevel J)
      (le_trans (mul_le_mul_left two (mul_le_mul_right _
        (mul_le_mul_left (num 256) (Order.succ_le_succ tower_positive))))
        (binary_length_correct (size towerLevel J)).andE₁))

private theorem payment (J L T : PTm n) (h : Γ ⊢[PRAAx] le (minimumLength J T) L) :
    let A := marginDen J T
    let W := unit (two*succ (reportSplitStage towerLevel J L))
    let x := monus W A
    Γ ⊢[PRAAx] le (num 8) L ⋏ le T L ⋏ le (x+A) W ⋏
      lt (cost J*(A*W)) (x*unit (prescribedStage one J L)) := by
  intro A W x
  have hA : Γ ⊢[PRAAx] le one A := unit_positive _
  have hC : Γ ⊢[PRAAx] le one (cost J) :=
    Common.one_le_mul _ _ (by ipra_pos) (cost_cap_positive towerLevel J tower_positive)
  have base : Γ ⊢[PRAAx] le (cost J*(two*A)) L := le_trans (le_add_left _ _) h
  have size := size_of_length J L (cost J*(two*A)) one (by ipra_pos with [hA,hC])
    (le_congr (.eqRefl _) (one_mul _).eqSymm base)
  have stage : Γ ⊢[PRAAx] le (unit (prescribedStage one J L)) W :=
    le_trans (stage_mono towerLevel J L tower_positive) (unit_monotone
      (le_congr (stage_readback towerLevel J L) (.eqRefl _) (by ipra_le!)))
  have fit : Γ ⊢[PRAAx] le (two*A) W := by
    ipra_le! with [mul_le_mul_right (two*A) hC,size,stage]
  have e : Γ ⊢[PRAAx] W ≐ A+x := eq_add_of_le (by ipra_le! with [fit])
  have hx : Γ ⊢[PRAAx] le one x := by ipra_le! with [hA,fit,e]
  have price : Γ ⊢[PRAAx] le (W*(cost J*A)) ((two*x)*(cost J*A)) :=
    mul_le_mul_right _ (by ipra_le! with [fit,e])
  have first : Γ ⊢[PRAAx] le (T+num 8) L := le_trans (le_add_right _ _) h
  exact .andI (le_trans (le_add_left _ _) first) (.andI (le_trans (le_add_right _ _) first)
    (.andI (by ipra_le! with [e]) (by ipra_le! with [price,Order.mul_lt_mul_left hx size])))

/-- A listed root right of the T-cut in the inner box at level one
forces the level-18480 count to be positive. A zero count would put the
entire second principal list at least 1/(64T) away from this root. -/
theorem positive_count (J L T S X U i : PTm n)
    (hβ : Γ ⊢[PRAAx] le (num 89) (majorantBits towerLevel J))
    (hL : Γ ⊢[PRAAx] le (minimumLength J T) L) (hT : Γ ⊢[PRAAx] le one T)
    (hX : Γ ⊢[PRAAx] le ((num 16*(two*T))*X) ((num 8*(two*T)+one)*S))
    (hU : Γ ⊢[PRAAx] le (S*(J+num 4)) U)
    (hi : Γ ⊢[PRAAx] lt i (length (principalRoots one J L))) :
    let z := entry (principalRoots one J L) i
    (Γ ⊢[PRAAx] strictInterior J one zero (J+num 3) z) →
    (Γ ⊢[PRAAx] lt ((num 8*T+one)*rawDen z) ((num 16*T)*rootAbscissa J z)) →
    (Γ ⊢[PRAAx] le one (crossingCount J S X U (principalRoots towerLevel J L))) := by
  intro z inside cut
  let D := rawDen z
  let G := num 64*T
  let W := unit (two*succ (reportSplitStage towerLevel J L))
  let x := monus W (marginDen J T)
  ipra_rcases payment J L T hL as ⟨large,mesh,fit,price⟩
  have hG : Γ ⊢[PRAAx] le one G := by ipra_pos with [hT] using [G]
  have hc : Γ ⊢[PRAAx] canonical z :=
    canonical_coefficient_at _ i (principal_roots_canonical one J L (le_refl one) large) hi
  ipra_rcases interior_coordinates J one zero (J+num 3) z (le_refl _) inside as ⟨left,right,down,up⟩
  have hD := raw_den_positive (Γ := Γ) z
  have eq : Γ ⊢[PRAAx] realPositive J z ≐ realNegative z+rootAbscissa J z :=
    eq_add_of_le (by ipra_le! with [inside.andE₁])
  have half : Γ ⊢[PRAAx] le (D+two*realNegative z) (two*realPositive J z) := by
    apply Common.mul_cancel_le (by ipra_pos with [hT] : Γ ⊢[PRAAx] le one (num 8*T))
    ipra_le! with [cut,congrMul (.eqRefl (num 16*T)) eq,hD] using [D]
  ipra_rcases point_bounds J z hc half
    (by ipra_le! with [inside.andE₂.andE₁,hD])
    (by ipra_le! with [down,hD]) (by ipra_le! with [up,hD]) as ⟨rad,re,abs⟩
  have small := root_small_tower J L i large hi rad re abs
  have sep : Γ ⊢[PRAAx] le (num 15*G) (num 8*one*unit (gapBits T)) := by
    have hgap : Γ ⊢[PRAAx] le (num 128*T) (unit (gapBits T)) := (binary_length_correct _).andE₁
    ipra_le! with [hgap,hT] using [G]
  have low := covered_table_lower_at_reserve towerLevel J L T one zero (J+num 3) z one G
    (gapBits T) x tower_positive hβ large hT (le_refl _) (by ipra_le!) hG hc inside cut
    (mesh_of_length towerLevel L _ T tower_positive large mesh) sep fit
  have node := centered_root_coordinates J one zero (J+num 3) z (le_refl _) inside hc
  ipra_cases zero_or_succ (crossingCount J S X U (principalRoots towerLevel J L)) as [none,positive]
  · have excl := high_cut_of_zero towerLevel J L T S X U tower_positive large.wk hT.wk hX.wk hU.wk none
    have apart := apart_of_high_cut J T one zero (J+num 3) _ one G _ _ _ _ z hD.wk hG.wk
      node.wk cut.wk left.wk right.wk down.wk up.wk excl
    exact lower_bounded_absurd _ _ _ _ _ _ (Common.one_le_mul _ _ (unit_positive _) (unit_positive _))
      (unit_positive _) (low.wk.impE apart) small.wk price.wk
  · exact le_congr (.eqRefl _) positive.eqSymm (Common.one_le_succ _)

#print axioms reserve
#print axioms positive_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTowerCount
