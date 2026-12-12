import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCentre

/-! Separate the regular root list from a real centre using only
determinant margins already established along the path. The
closed margin is read at the current index, including the last. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealMeshApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open FarRightSums (ordinals untwistedRoots)
open GaussianCoefficientNameBounds (unit subst_unit bounded_radius_mono)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count)
open MarginFamilyCharacters (charTableF charData charCap subst_charCap)
open MarginFamilyPropagation (familyTable transferNum transferDen)
open MarginStepClosedForm (closedNum closedDen)
open MarginStepInduction (allBelow)
open MarginStepPropagation (tableValue)
open QuarticTaylorCoefficientProgram (anchor)
open RHContourRealCentre (point position)
open RHContourRealPath (steps)
open RealSegmentMargin (closeNum)
open TubeMarksNodes (factorsApart)
open VerticalSchemaApart (mesh_point_apart sepDen sep_den_positive)
open VerticalSchemaLists (apart_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem vertex (J W C E D j : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le C E) (half : Γ ⊢[PRAAx] le E (two*C+one))
    (hj : Γ ⊢[PRAAx] le j (steps W C E D)) :
    Γ ⊢[PRAAx] canonical (point J W E D j) ⋏
      bounded (point J W E D j) (monus (num 16*anchor J) (num 7)) (num 16) := by
  have pos := position J W C E D j hW hE hD hC half hj
  refine .andI pos.andE₁ (bounded_radius_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos) ?_ pos.andE₂)
  ipra_le! with [eq_add_of_le (RealSegmentVertex.four_le_anchor (Γ := Γ) J),
    eq_add_of_le (FinePositionVertex.seven_le_anchor (Γ := Γ) J)]

variable (q J k kp a D Gn B Ek S : PTm 1)

def det (c : PTm 2) :=
  tableValue (familyTable charTableF (ordinals (succ (count q))) (charData q J k kp)
    (succ (count q))) c

def numProgram :=
  closedNum a D (transferNum (succ (count q)) one S (closeNum (num 16) q J B) Ek Gn S)
    (transferDen S Ek S) (num 16) one S (pw (charCap q J) (succ (count q)))

def denProgram := closedDen D (transferDen S Ek S) S

def guards (x T t U : PTm n) :=
  let Q := inst1 q x
  let M := charCap Q (inst1 J x)
  let G := inst1 Gn x
  let L := inst1 D x
  let H := inst1 Ek x
  let N := inst1 B x
  let V := inst1 S x
  (Q ≐ succ (pred Q)) ⋏ le (num 550) (inst1 k x) ⋏
  (PrincipalTaylorSplit.status Q (inst1 J x) (inst1 kp x) ≐ one) ⋏
  le one L ⋏ le one H ⋏ le one (inst1 a x) ⋏ le one U ⋏
  (V ≐ two*(t*succ G)) ⋏ le (num 2048*(U*(pw M (succ (count Q))*L*pw two (two*(U*succ G))))) t ⋏
  le T (U*V) ⋏ le H (unit (succ (inst1 k x))) ⋏ le H (unit (succ (inst1 kp x))) ⋏
  le (L*(two*pw two (two*(U*succ G)))*pw M (count Q)) N ⋏
  le (two*N) H ⋏ le (succ (count Q)*inst1 (closeNum (num 16) q J B) x) H

ipra_subst guards [subst_unit,PrincipalTaylorSplit.subst_status,subst_charCap,
  GeneratedExponentTables.subst_count]

theorem mesh (c : PTm 2) (x T t U F i j : PTm n)
    (ready : Γ ⊢[PRAAx] guards q J k kp a D Gn B Ek S x T t U)
    (wide : Γ ⊢[PRAAx] le (sepDen (inst1 q x) (inst1 J x) (inst1 D x) (inst1 Gn x) U) F)
    (hj : Γ ⊢[PRAAx] le j i) (hi : Γ ⊢[PRAAx] le i T)
    (pos : Γ ⊢[PRAAx] canonical (inst2 c j x) ⋏
      bounded (inst2 c j x) (monus (num 16*anchor (inst1 J x)) (num 7)) (num 16))
    (below : Γ ⊢[PRAAx] allBelow (det q J k kp c) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) i x) :
    Γ ⊢[PRAAx] factorsApart (append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
      (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x))) (inst2 c j x) one F := by
  simp only [guards] at ready
  ipra_rcases ready as ⟨hq,hk,hsp,hD,hEk,ha,hU,eS,ht,hT,hEk1,hEk2,hB,small,hEkN⟩
  have far := mesh_point_apart c q J k kp a D Gn B Ek S T x i j t U hj hi hq hk hsp hD hEk ha hU
    eS ht hT hEk1 hEk2 hB small hEkN pos.andE₁ pos.andE₂ below
  have den := sep_den_positive (inst1 q x) (inst1 J x) (inst1 D x) (inst1 Gn x) U hD
  exact apart_mono _ _ _ _ _ _ den (le_trans den wide) (mul_le_mul_left one wide) far

#print axioms vertex
#print axioms mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealMeshApart
