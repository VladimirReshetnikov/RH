import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSharedReading

/-! # Uniform precision for sharing relations over a finite family

For each representative, use its own relation at every target. Take
the maximum over these ordered pairs before choosing the eigenrow.
The two nested maxima only visit indices in the family. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx maxT subst_maxT le_maxT_l le_maxT_r)
open RationalDetectingBlock (splitCost subst_splitCost)
open RationalMatrixHorner (stableDepth subst_stableDepth nestingBound subst_nestingBound)
open RationalPrimeSplitting (summand subst_summand deg subst_deg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H : PTm 2} {p a m h L x i j : PTm n}

def sharedPairDepth (p m h t A B : PTm n) :=
  maxT (maxT (splitCost p (summand B m h t) m h)
    (stableDepth p (m*h) (clearedMonic (relationScale p h t) A m h t)))
    (maxT (relationDepth p m h t A B) (nestingBound (m*h) (deg t)))

ipra_subst sharedPairDepth [subst_maxT,subst_splitCost,subst_summand,subst_stableDepth,
  subst_clearedMonic,subst_relationScale,subst_relationDepth,subst_nestingBound,subst_deg]

private def targetDepth (G H : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let data := sndT (var 1)
  let x := sndT (sndT data)
  sharedPairDepth (fstT (fstT data)) (sndT (fstT data)) (fstT (sndT data))
    (inst2 H i x) (inst2 G i x) (inst2 G (var 0) x)

private def sourceDepth (G H : PTm 2) : PTm 2 :=
  mx (targetDepth G H) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def sharedDepth (G H : PTm 2) (p m h L x : PTm n) :=
  mx (sourceDepth G H) L (pairT L (pairT (pairT p m) (pairT h x)))

ipra_subst sharedDepth [subst_mx,subst_pairT]

private theorem pair_le_shared (G H : PTm 2) (p m h x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (sharedPairDepth p m h (inst2 H i x) (inst2 G i x) (inst2 G j x))
      (sharedDepth G H p m h L x) := by
  have row := le_mx (sourceDepth G H) (x := pairT L (pairT (pairT p m) (pairT h x))) hi
  have col := le_mx (targetDepth G H) (x := pairT i (pairT (pairT p m) (pairT h x))) hj
  refine le_trans (le_congr ?_ (.eqRefl _) col) (le_congr ?_ (.eqRefl _) row)
  · ipra_eval! [targetDepth,subst_sharedPairDepth,subst_inst2]
  · ipra_eval! [sourceDepth,subst_mx,subst_pairT,subst_ap2]

theorem sharedDepth.bounds (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j L)
    (bound : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a) :
    let A := inst2 G i x
    let B := inst2 G j x
    let t := inst2 H i x
    Γ ⊢[PRAAx] le (splitCost p (summand B m h t) m h) a ⋏
      le (stableDepth p (m*h) (clearedMonic (relationScale p h t) A m h t)) a ⋏
      le (relationDepth p m h t A B) (pieceDepth a) ⋏
      le (nestingBound (m*h) (deg t)) (m+a) := by
  have total := le_trans (pair_le_shared G H p m h x hi hj) bound
  unfold sharedPairDepth at total
  have left := le_trans (le_maxT_l _ _) total
  have right := le_trans (le_maxT_r _ _) total
  exact ipra_and [le_trans (le_maxT_l _ _) left,le_trans (le_maxT_r _ _) left,
    le_trans (le_maxT_l _ _) (le_trans right (le_add_right a _)),
    le_trans (le_maxT_r _ _) (le_trans right (le_add_left a m))]

#print axioms sharedDepth.bounds

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
