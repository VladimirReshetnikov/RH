import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleRepetition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleAction

/-! # Inverse translations within reduction classes

Use the same fine tuple ranks for the points and the labels.
The point action translates by the inverse displacement, while
the left multiplication table translates labels forwards. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalProjectedEnergy (leftAction reroute reroute_at pointAction_reroute)
open RationalProjectedEnergy.Regular (pointAction)
open RationalTranslatedRank (tuple_action)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a : PTm n}

def fibrePermutation (rev : Bool) := reroute (Tuple.permutation rev) displacementRank

def fibreData (Q p m : PTm n) := pairT (Tuple.args Q m one) (levelData Q p m)

ipra_subst fibreData [subst_pairT,Tuple.subst_args,subst_levelData]

theorem fibrePermutation_at (rev : Bool) (Q p m i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (fibrePermutation rev) j (pairT i (fibreData Q p m)) ≐
      Tuple.move rev Q m one (tupleDisplacement Q p m i) j := by
  unfold fibrePermutation fibreData
  exact ipra_chain [reroute_at _ _ _ _ _ _,
    congrInst2 _ (.eqRefl _) (congrPairT (displacementRank_at Q p m i) (.eqRefl _)),
    Tuple.permutation_at rev Q m one _ j]

theorem fibre_action (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) :
    let Q := pw p a
    let N := Tuple.total Q m one
    let y := fibreData Q p m
    Γ ⊢[PRAAx] leftAction (pointAction (fibrePermutation true)) (fibrePermutation false)
      (fibrePermutation true) N N (pairT N y) y :=
  pointAction_reroute (P := Tuple.permutation true)
    (tuple_action m one (le_trans hp (le_base_pw ha))) (displacement_routes hp hm ha)

#print axioms fibrePermutation_at
#print axioms fibre_action

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
