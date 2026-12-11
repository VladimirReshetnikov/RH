import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripHorizontalBoundary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripInteriorRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripGrid
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-! # Boundary norm estimates on the original centered rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripBoundaryInputs

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open TwistThetaStripDampedPolynomial (damped)
open TwistThetaStripExponentialSchedule (cutoff)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaStripGrid (origin width height denominator imaginaryNumerator
  indexed_read point_read horizontal_edge_read denominator_positive node_bound width_bound)
open TwistThetaStripLeftBoundary (left_boundary_bound)
open TwistThetaStripRightBoundary (harmonicClock right_boundary_bound)
open TwistThetaStripHorizontalBoundary (horizontalCap horizontal_boundary_bound)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open RectangularGridIndex (last edge column row edge_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridPoint (Y b i : PTm n) : PTm n :=
  GaussianSquareGrid.node (origin Y) (denominator b) (width b) i

def boundaryRadius (Mleft Mright : PTm n) : PTm n := num 6*Mleft+num 70*Mright+one

/-- The three literal finite inputs to the strip estimates, guarded by
the corresponding original boundary relations. -/
def edgeInputsAt (P S k h b Mleft Mright i : PTm n) : Fm PTm n :=
  let Y := stripHeight S k h
  let q := evaluate P (gridPoint Y b i)
  let x := column (width b) i
  let y := row (width b) i
  ((x ≐ zero) ⟶ bounded q (Mleft*pw S (num 4)) one) ⋏
    (((x ≐ width b) ⟶ bounded q Mright (pw S k)) ⋏
      (((y ≐ zero) ⋎ (y ≐ height Y b)) ⟶ bounded q (horizontalCap S k h) one))

/-- The checked left, right and horizontal estimates apply to the same
stored damped polynomial and exact grid observation. -/
theorem boundary_bound_at (P N S k h p j b Mleft Mright i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hk : Γ ⊢[PRAAx] le one k)
    (hb : Γ ⊢[PRAAx] le one b) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock S k) p)
    (hj : Γ ⊢[PRAAx] le (stripHeight S k h) j)
    (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight S k h) b)))
    (hit : Γ ⊢[PRAAx] edge (width b) (height (stripHeight S k h) b) i ≐ one)
    (inputs : Γ ⊢[PRAAx] edgeInputsAt P S k h b Mleft Mright i) :
    Γ ⊢[PRAAx] bounded (evaluate (damped P N S k h p (cutoff S k h j))
      (gridPoint (stripHeight S k h) b i)) (boundaryRadius Mleft Mright) one := by
  let Y := stripHeight S k h
  let D := denominator b
  let x := column (width b) i
  let y := row (width b) i
  let B := imaginaryNumerator Y b y
  let z := gridPoint Y b i
  let Q := damped P N S k h p (cutoff S k h j)
  let C := boundaryRadius Mleft Mright
  let U := unit j
  let S₄ := pw S (num 4)
  have dPos := denominator_positive b hb
  have uPos := unit_positive (Γ := Γ) j
  have sPos := pw_one_le hS (num 4)
  have read := indexed_read Y b i hb
  have disk := node_bound Y b i hb hi
  have region := width_bound Y b i hi
  have rate : Γ ⊢[PRAAx] le (harmonicClock S k) p := le_trans (le_add_right _ _) hp
  have allEdges := edge_cases _ _ _ hit
  ipra_cases allEdges as [vertical, horizontal] with [inputs, dPos, uPos, sPos, read, disk, region, rate, hP, hS, hk, hj, hb]
  · ipra_cases vertical as [left, right] with [inputs, dPos, uPos, sPos, read, disk, region, rate, hP, hS, hb]
    · let Δ := (x ≐ zero) :: ((x ≐ zero) ⋎ (x ≐ width b)) :: Γ
      have atLeft : Δ ⊢[PRAAx] z ≐ node zero B D :=
        (GaussianSquareGrid.coordinate_congr (origin Y) D left (.eqRefl y)).eqTrans (point_read Y b zero y hb)
      have bound := left_boundary_bound P N S k h p j (Mleft*S₄) B D hS dPos hP
        (bound_congr atLeft (.eqRefl _) (.eqRefl _) disk)
        (bound_congr (GaussianRationalMonicReduction.evaluate_congr (.eqRefl P) atLeft)
          (.eqRefl _) (.eqRefl _) (inputs.andE₁.impE left))
      have paid : Δ ⊢[PRAAx] le (((U+num 5)*(Mleft*S₄))*one) (C*(S₄*U)) := by
        dsimp only [C, boundaryRadius]
        ipra_le! with [uPos]
      exact bound_congr (GaussianRationalMonicReduction.evaluate_congr (.eqRefl Q) atLeft.eqSymm) (.eqRefl _) (.eqRefl _)
        (bounded_radius_mono _ _ _ _ _ (positive_product _ _ sPos uPos) (le_refl one) paid bound)
    · let Δ := (x ≐ width b) :: ((x ≐ zero) ⋎ (x ≐ width b)) :: Γ
      have cap := right_boundary_bound P N S k h p j x D Mright B hS dPos region rate hP
        (bound_congr read (.eqRefl _) (.eqRefl _) disk)
        (bound_congr (GaussianRationalMonicReduction.evaluate_congr (.eqRefl P) read)
          (.eqRefl _) (.eqRefl _) (inputs.andE₂.andE₁.impE right))
      have paid : Δ ⊢[PRAAx] le (((num 64*U+num 6)*Mright)*one) (C*U) := by
        dsimp only [C, boundaryRadius]
        ipra_le! with [uPos]
      exact bound_congr (GaussianRationalMonicReduction.evaluate_congr (.eqRefl Q) read.eqSymm) (.eqRefl _) (.eqRefl _)
        (bounded_radius_mono _ _ _ _ _ uPos (le_refl one) paid cap)
  · have absY := horizontal_edge_read Y b y horizontal
    have cap := horizontal_boundary_bound P N S k h p j x D B hS hk dPos region absY hj hP
      (bound_congr read (.eqRefl _) (.eqRefl _) disk)
      (bound_congr (GaussianRationalMonicReduction.evaluate_congr (.eqRefl P) read)
        (.eqRefl _) (.eqRefl _) (inputs.andE₂.andE₂.impE horizontal))
    have oneCap := GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl one) Common.one_le_two cap
    exact bound_congr (GaussianRationalMonicReduction.evaluate_congr (.eqRefl Q) read.eqSymm) (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (by dsimp only [C, boundaryRadius]; ipra_le!) oneCap)

#print axioms boundary_bound_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripBoundaryInputs
