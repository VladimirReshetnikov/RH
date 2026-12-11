import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinPoleTest
import IPRADerivations.Core.EvalTactics

/-! An explicit mesh for the two-list pole test. Sum the scalar
entry costs to cover both lists, then choose the degree, mesh and
turn precision so the total counting error is strictly below one. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourModelBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append)
open ContourCountRoots (capped offSides)
open ContourJoinPoleTest (modelH modelV modelDatum)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn rectangle_two_list_count counts_differ_absurd)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_symmetric norm_from_distance_same)
open GaussianRationalL1 (rawDen subst_rawDen)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedPoleStripGeometry (cap)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRectangleSubdivision (rectangle)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RHContourListsAppend (capped_of_append subst_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def capData (J S U R : PTm n) := pairT (pairT J S) (pairT U R)

private def capBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let z := entry (sndT b) (var 0)
  cap (fstT a) (sndT a) (fstT b) z+sndT a*rawDen z

private theorem read (J S U R i : PTm n) :
    Γ ⊢[PRAAx] inst2 capBody i (capData J S U R) ≐ cap J S U (entry R i)+S*rawDen (entry R i) := by
  ipra_eval [capBody,capData,subst_cap,subst_entry,subst_rawDen]

def commonCap (J S U R : PTm n) := ap2 (sumF capBody) (length R) (capData J S U R)

ipra_subst commonCap [capData,subst_length]

theorem all_caps (J S U R : PTm n) :
    Γ ⊢[PRAAx] capped J S U R (commonCap J S U R) (commonCap J S U R) := by
  unfold capped
  ipra_enter [hi] using [subst_commonCap]
  ipra_scope i sh _
  have h := le_congr (read (sh J) (sh S) (sh U) (sh R) i) (.eqRefl _)
    (LeanProofs.IPRA.term_le_sum capBody (x := capData (sh J) (sh S) (sh U) (sh R)) hi)
  exact .andI (le_trans (le_add_right _ _) h) (le_trans (le_add_left _ _) h)

def precision (Ru Rt : PTm n) := succ (num 5*length Ru+num 5*length Rt)

def meshFloor (J S U H Ru Rt : PTm n) :=
  let B := commonCap J S U (append Ru Rt)
  let N := minDegree B B (perimeterBound H) one (precision Ru Rt)
  minMesh N (perimeterBound H) one (precision Ru Rt)+num 36*precision Ru Rt

/-- The actual mesh-weighted rectangular sum of the differences of
the two lists of poles. -/
def model (J S X U Ru Rt F : PTm n) :=
  let A := jointMesh F Ru Rt
  rectangle modelH modelV (leftOn A X) zero (modelDatum J S U Ru Rt A)
    (widthOn A S X) (heightOn A U)

/-- Different counts force norm greater than five on every refinement
meeting the explicit mesh floor. -/
theorem excludes_five (J S X U H Ru Rt F : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (offU : Γ ⊢[PRAAx] offSides J S X U Ru) (offT : Γ ⊢[PRAAx] offSides J S X U Rt)
    (differ : Γ ⊢[PRAAx] neg (crossingCount J S X U Ru ≐ crossingCount J S X U Rt))
    (mesh : Γ ⊢[PRAAx] le (meshFloor J S U H Ru Rt) F) :
    Γ ⊢[PRAAx] neg (bounded (model J S X U Ru Rt F) (num 5) one) := by
  let B := commonCap J S U (append Ru Rt)
  let T := precision Ru Rt
  let N := minDegree B B (perimeterBound H) one T
  let t := binaryLength (num 30*T)
  have hT : Γ ⊢[PRAAx] le one T := Common.one_le_succ _
  have hm : Γ ⊢[PRAAx] le (num 36*T) F := le_trans (le_add_left _ _) mesh
  have hF : Γ ⊢[PRAAx] le one F := le_trans (by ipra_pos with [hT]) hm
  ipra_rcases capped_of_append J S U Ru Rt B B (all_caps (Γ := Γ) J S U (append Ru Rt))
    as ⟨capsU,capsT⟩
  have near := rectangle_two_list_count J S X U H Ru Rt F B B N t zero T hS hX hU hF hT
    offU offT capsU capsT (le_refl _) (le_trans (le_add_right _ _) mesh) hm
    (binary_length_correct _).andE₁
  have gap : Γ ⊢[PRAAx] lt (num 5*length Ru+num 5*length Rt+num 5*T) (num 6*T) := by
    ipra_le! using [T,precision]
  refine .impI (counts_differ_absurd _ _ t zero _ T Fm.bot hT.wk differ.wk ?_ gap.wk)
  exact norm_from_distance_same hT.wk (distance_symmetric _ _ _ _ hT near).wk
    (bounded_radius_mono _ (num 5) one (num 5*T) T (le_refl _) hT.wk (by ipra_le!) Prf.hyp0)

#print axioms all_caps
#print axioms excludes_five

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourModelBound
