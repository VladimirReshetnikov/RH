import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSegment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowPath

/-! Transfer coefficient observations from one endpoint of a marked
side segment to the other. This constructs the path and its program,
using the same clock for a full side, a subsegment or a stationary step. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSegmentPath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open AgreementChainModel (centreApart modelRadius)
open ChartDictionaryAffine (centreCap)
open ContourJoinNodeClear (onContour subst_onContour)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalHorner (ofGaussian_canonical)
open GaussianRationalMetric (bounded)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RHContourChartStep (rows subst_rows subst_centreApart)
open RHContourRowPath (path precision stage subst_stage finish)
open RHContourSegment (side atStep scale vector stays on_mesh)
open WeightedContourNode (residue)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def control (P K rb κ f r0 Ru Rt c F L B : PTm n) : Fm PTm n :=
  centreApart rb Ru Rt c one F ⋏ centreCap (polyTable K rb κ f r0) c one (two*F) L one ⋏
    centreCap P c one (two*F) B one

ipra_subst control

def column (J S X U P K rb κ f r0 Ru Rt F L B A x : PTm n) : Fm PTm n :=
  .all (onContour (Syn.shift A) (Syn.shift S) (Syn.shift X) (Syn.shift U) (Syn.shift x) (var 0) ⟶
    control (Syn.shift P) (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f)
      (Syn.shift r0) (Syn.shift Ru) (Syn.shift Rt)
      (centered (Syn.shift J) (Syn.shift x) (Syn.shift A*Syn.shift S) (var 0)
        (Syn.shift A*Syn.shift U)) (Syn.shift F) (Syn.shift L) (Syn.shift B))

ipra_subst column [Syn.shift_subst,Syn.subst_shift]

def mesh (J S X U P K rb κ f r0 Ru Rt F L B A : PTm n) : Fm PTm n :=
  .all (column (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (Syn.shift P)
    (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f) (Syn.shift r0)
    (Syn.shift Ru) (Syn.shift Rt) (Syn.shift F) (Syn.shift L) (Syn.shift B)
    (Syn.shift A) (var 0))

ipra_subst mesh [Syn.shift_subst,Syn.subst_shift]

def controls (J S X U P K rb κ f r0 Ru Rt F L B : PTm n) : Fm PTm n :=
  .all (le one (var 0) ⟶ mesh (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (Syn.shift P)
    (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift f) (Syn.shift r0) (Syn.shift Ru)
    (Syn.shift Rt) (Syn.shift F) (Syn.shift L) (Syn.shift B) (var 0))

ipra_subst controls [Syn.shift_subst,Syn.subst_shift]

theorem at_node (J S X U P K rb κ f r0 Ru Rt F L B A x j : PTm n)
    (all : Γ ⊢[PRAAx] controls J S X U P K rb κ f r0 Ru Rt F L B)
    (hA : Γ ⊢[PRAAx] le one A) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] control P K rb κ f r0 Ru Rt (centered J x (A*S) j (A*U)) F L B := by
  ipra_specialize all at A as grid with [hA] using [controls]
  ipra_specialize grid at x as col using [mesh]
  ipra_elim col at j with [on] using [column]

private theorem control_congr {P K rb κ f r0 Ru Rt c c' F L B : PTm n}
    (e : Γ ⊢[PRAAx] c ≐ c') (h : Γ ⊢[PRAAx] control P K rb κ f r0 Ru Rt c F L B) :
    Γ ⊢[PRAAx] control P K rb κ f r0 Ru Rt c' F L B := by
  ipra_transport h with [e]

theorem along (J S X U P K rb κ f r0 Ru Rt F L B A x j y l T i : PTm n)
    (all : Γ ⊢[PRAAx] controls J S X U P K rb κ f r0 Ru Rt F L B)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (a : Γ ⊢[PRAAx] onContour A S X U x j) (b : Γ ⊢[PRAAx] onContour A S X U y l)
    (same : Γ ⊢[PRAAx] side A S X U x j y l)
    (hT : Γ ⊢[PRAAx] le one T) (hi : Γ ⊢[PRAAx] le i T) :
    Γ ⊢[PRAAx] control P K rb κ f r0 Ru Rt
      (atStep (centered J x (A*S) j (A*U)) (centered J y (A*S) l (A*U)) T i) F L B := by
  have h := at_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ all (Common.one_le_mul _ _ hT hA)
    (stays _ _ _ _ _ _ _ _ _ _ hi a b same)
  exact control_congr (on_mesh J A S U x j y l T i hA hS hT hi).eqSymm h

def data (a b T F : PTm n) := pairT (pairT a b) (pairT T F)
def centres : PTm 2 :=
  atStep (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0)
def directions : PTm 2 :=
  vector (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

ipra_subst data

theorem centre_at (a b T F i : PTm n) :
    Γ ⊢[PRAAx] inst2 centres i (data a b T F) ≐ atStep a b T i := by
  ipra_eval [centres,data]

theorem direction_at (a b T F i : PTm n) :
    Γ ⊢[PRAAx] inst2 directions i (data a b T F) ≐ vector a b T F := by
  have ab := fst_pair (Γ := Γ) (pairT a b) (pairT T F)
  have tf := snd_pair (Γ := Γ) (pairT a b) (pairT T F)
  simp only [directions,inst2,RHContourSegment.subst_vector,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_one,data]
  ipra_congr (vector (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [(congrFst ab).eqTrans (fst_pair a b),(congrSnd ab).eqTrans (snd_pair a b),
     (congrFst tf).eqTrans (fst_pair T F),(congrSnd tf).eqTrans (snd_pair T F)]

def funded (Ru Rt F M L B N T p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    le (modelRadius (Syn.shift Ru) (Syn.shift Rt) (Syn.shift F) (Syn.shift M)*
      unit (precision (Syn.shift Ru) (Syn.shift Rt) (Syn.shift F) (Syn.shift M) (Syn.shift L)
        (Syn.shift B) (Syn.shift N) (Syn.shift T) (Syn.shift p) (succ (var 0))+two))
      (one*unit (succ (Syn.shift N))))

ipra_subst funded [Syn.shift_subst,Syn.subst_shift,modelRadius]

private theorem stage_congr {P N K rb κ f r0 Ru Rt a b c d m t v F M L B k : PTm n}
    (ea : Γ ⊢[PRAAx] a ≐ c) (eb : Γ ⊢[PRAAx] b ≐ d) (et : Γ ⊢[PRAAx] t ≐ v)
    (h : Γ ⊢[PRAAx] stage P N K rb κ f r0 Ru Rt a b m t F M L B k) :
    Γ ⊢[PRAAx] stage P N K rb κ f r0 Ru Rt c d m v F M L B k := by
  ipra_transport h with [ea,eb,et]

/-- One interpolation step, including the two reads of the centre
program and the read of the direction program. -/
theorem step (P N K rb κ f r0 Ru Rt F M L B T p i a b : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T) (hi : Γ ⊢[PRAAx] lt i T)
    (small : Γ ⊢[PRAAx] bounded (vector a b T F) one (num 4))
    (before : Γ ⊢[PRAAx] control P K rb κ f r0 Ru Rt (atStep a b T i) F L B)
    (after : Γ ⊢[PRAAx] control P K rb κ f r0 Ru Rt (atStep a b T (succ i)) F L B)
    (paid : Γ ⊢[PRAAx] funded Ru Rt F M L B N T p) :
    let z := data a b T F
    Γ ⊢[PRAAx] stage P N K rb κ f r0 Ru Rt (inst2 centres i z) (inst2 centres (succ i) z)
      (scale F) (inst2 directions i z) F M L B (precision Ru Rt F M L B N T p (succ i)) := by
  intro z
  ipra_specialize paid at i as cost with [hi] using [funded,modelRadius]
  have h : Γ ⊢[PRAAx] stage P N K rb κ f r0 Ru Rt (atStep a b T i) (atStep a b T (succ i))
      (scale F) (vector a b T F) F M L B (precision Ru Rt F M L B N T p (succ i)) :=
    .andI small (.andI (RHContourSegment.step _ _ _ _ _ hT hF)
      (.andI before.andE₁ (.andI after.andE₁
        (.andI before.andE₂.andE₁ (.andI before.andE₂.andE₂ cost)))))
  exact stage_congr (centre_at a b T F i).eqSymm (centre_at a b T F (succ i)).eqSymm
    (direction_at a b T F i).eqSymm h

theorem rows_congr {P N K rb κ f r0 Ru Rt c c' m p : PTm n}
    (e : Γ ⊢[PRAAx] c ≐ c') (h : Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt c m p) :
    Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt c' m p := by
  ipra_transport h with [e]

theorem route (J S X U A x j y l P N K rb κ f r0 Ru Rt F M L B T p : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (a : Γ ⊢[PRAAx] onContour A S X U x j) (b : Γ ⊢[PRAAx] onContour A S X U y l)
    (same : Γ ⊢[PRAAx] side A S X U x j y l)
    (all : Γ ⊢[PRAAx] controls J S X U P K rb κ f r0 Ru Rt F L B)
    (paid : Γ ⊢[PRAAx] funded Ru Rt F M L B N T p)
    (small : Γ ⊢[PRAAx] bounded
      (vector (centered J x (A*S) j (A*U)) (centered J y (A*S) l (A*U)) T F) one (num 4)) :
    Γ ⊢[PRAAx] path centres directions
      (data (centered J x (A*S) j (A*U)) (centered J y (A*S) l (A*U)) T F)
      P N K rb κ f r0 Ru Rt (scale F) F M L B T p := by
  ipra_enter [hi] with [hF,hT,hS,hA,a,b,same,all,paid,small]
  refine step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF hT hi small ?_ ?_ paid
  · exact along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ all hS hA a b same hT (le_of_lt hi)
  · exact along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ all hS hA a b same hT hi

/-- Propagate the observation between two arbitrary points of one
side in exactly T steps. -/
theorem line (J S X U A x j y l P N K rb κ f r0 Ru Rt F M L B T p : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (a : Γ ⊢[PRAAx] onContour A S X U x j) (b : Γ ⊢[PRAAx] onContour A S X U y l)
    (same : Γ ⊢[PRAAx] side A S X U x j y l)
    (all : Γ ⊢[PRAAx] controls J S X U P K rb κ f r0 Ru Rt F L B)
    (paid : Γ ⊢[PRAAx] funded Ru Rt F M L B N T p)
    (small : Γ ⊢[PRAAx] bounded
      (vector (centered J x (A*S) j (A*U)) (centered J y (A*S) l (A*U)) T F) one (num 4))
    (hN : Γ ⊢[PRAAx] le one N) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (start : Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt (centered J x (A*S) j (A*U)) (scale F)
      (precision Ru Rt F M L B N T p zero)) :
    Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt (centered J y (A*S) l (A*U)) (scale F) p := by
  let z := centered J x (A*S) j (A*U)
  let w := centered J y (A*S) l (A*U)
  have hAS := Common.one_le_mul _ _ hA hS
  have first : Γ ⊢[PRAAx] inst2 centres zero (data z w T F) ≐ z :=
    (centre_at _ _ _ _ _).eqTrans (by ipra_gauss_eq with [hAS,hT] using
      [z,w,centered,atStep,radiusPoint,GaussianDominantPairAlgebra.radiusNumerator])
  have last : Γ ⊢[PRAAx] inst2 centres T (data z w T F) ≐ w :=
    (centre_at _ _ _ _ _).eqTrans (by ipra_gauss_eq with [hAS,hT] using
      [z,w,centered,atStep,radiusPoint,GaussianDominantPairAlgebra.radiusNumerator])
  have travel := route J S X U A x j y l P N K rb κ f r0 Ru Rt F M L B T p
    hF hT hS hA a b same all paid small
  have init : Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt (inst2 centres zero (data z w T F)) (scale F)
      (precision Ru Rt F M L B N T p zero) := rows_congr first.eqSymm start
  have result := finish centres directions (data z w T F) P N K rb κ f r0 Ru Rt (scale F)
    F M L B T p hF hN hP (radius_bounded _ _ (Common.one_le_mul _ _ Common.one_le_two hF))
    res travel init
  exact rows_congr last result

#print axioms route
#print axioms line
#print axioms along
#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSegmentPath
