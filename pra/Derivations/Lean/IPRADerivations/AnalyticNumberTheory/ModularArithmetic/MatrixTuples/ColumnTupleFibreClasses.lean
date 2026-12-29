import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFibreAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassRefinementTrace

/-! # Transitivity inside the fibres of matrix reduction

The displacement indexed by the current point sends it to its
representative under inverse translation. Every other translation
also stays inside the fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis.RationalCoordinateProjection
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a i : PTm n}

theorem fibre_reaches_at (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    Γ ⊢[PRAAx] reachesClassAt (fibrePermutation true) lowerRank raiseRank (Tuple.total Q m one)
      (fibreData Q p m) (levelData Q p m) i := by
  unfold reachesClassAt
  ipra_witness i using [subst_lt,subst_inst2,subst_pairT]
  refine .andI hi ?_
  exact ipra_chain [fibrePermutation_at true _ _ _ _ _,tupleDisplacement_reaches hp hm ha hi,
    ← raiseRank_at (pw p a) p m (tupleBase (pw p a) p m i),
    ← congrInst2 raiseRank (lowerRank_at _ _ _ _) (.eqRefl _)]

theorem fibre_reaches (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) :
    let Q := pw p a
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] reachesClasses (fibrePermutation true) lowerRank raiseRank N N
      (fibreData Q p m) (levelData Q p m) := by
  unfold reachesClasses
  ipra_enter [hi] with [hp,hm,ha] using [subst_reachesClassAt,Tuple.subst_total,subst_fibreData,subst_levelData]
  exact fibre_reaches_at hp hm ha hi

theorem fibre_preserves (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) :
    let Q := pw p a
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] preservesClasses (fibrePermutation true) lowerRank N N (fibreData Q p m) (levelData Q p m) := by
  unfold preservesClasses staysInClass
  ipra_enter [hi,hj] with [hp,hm,ha] using [Tuple.subst_total,subst_fibreData,subst_levelData,
    subst_pairT,subst_inst2]
  ipra_rw [fibrePermutation_at] using [subst_inst2]
  refine .andI (Tuple.move_lt true (le_trans hp (le_base_pw ha)) (tupleDisplacement_lt hp hm ha hi) hj) ?_
  exact ipra_chain [lowerRank_at _ _ _ _,(tupleDisplacement_fibre hp hm ha hi hj).andE₂,
    ← lowerRank_at _ _ _ _]

#print axioms fibre_reaches_at
#print axioms fibre_reaches
#print axioms fibre_preserves

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
