import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFibreTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassCommutant

/-! # Coarse traces of commuting tuple operators

For an operator commuting with fine translations, the coarse
operator can be computed by pulling back, applying the operator,
and reading at the chosen representatives. This applies to every
table of translates, with no centrality assumption on its entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 22400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalCoordinateProjection (rows subst_rows class_fixedColumns)
open RationalMatrixAlgebra
open RationalProjectedEnergy (preserves preserves_at subst_preserves averageReader_commutant
  pointAction_reroute_at)
open RationalProjectedEnergy.Regular (pointAction)
open RationalTranslatedRank (tupleTable tupleAction tuple_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m a i O : PTm n}

def coarseRead (Q p m O : PTm n) :=
  let N := Tuple.total Q m one
  let d := Tuple.total p m one
  let w := levelData Q p m
  matMul (rows raiseRank d N w) (matMul O (rows lowerRank N d w) N N d) d N d

ipra_subst coarseRead [subst_matMul,subst_rows,Tuple.subst_total,subst_levelData]

theorem fibre_operator (Q p m i : PTm n) :
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] inst2 (pointAction (fibrePermutation true)) i (pairT N (fibreData Q p m)) ≐
      tupleOperator Q m (tupleDisplacement Q p m i) :=
  (pointAction_reroute_at (Tuple.permutation true) displacementRank _ (Tuple.args Q m one)
    (levelData Q p m) i).eqTrans (congrInst2 _ (displacementRank_at _ _ _ _) (.eqRefl _))

theorem preserves_fibre (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a)
    (op : let Q := pw p a
      let N := Tuple.total Q m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args Q m one))) :
    let Q := pw p a
    let N := Tuple.total Q m one
    Γ ⊢[PRAAx] preserves (pointAction (fibrePermutation true)) O N N (pairT N (fibreData Q p m)) := by
  unfold preserves
  ipra_enter [hi] with [hp,hm,ha,op] using [subst_matEq,subst_matMul,subst_inst2,subst_pairT,
    subst_fibreData,Tuple.subst_total,Tuple.subst_args,subst_preserves]
  ipra_rw [fibre_operator] using [subst_matEq,subst_matMul]
  exact preserves_at op (tupleDisplacement_lt hp hm ha hi)

theorem tuple_trace_of_commutant (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one))
    (op : let Q := pw p a
      let N := Tuple.total Q m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args Q m one))) :
    let Q := pw p a
    Γ ⊢[PRAAx] RationalMatrixAverages.test (tupleOperator p m (tupleBase Q p m i))
      (coarseRead Q p m O) (Tuple.total p m one) ≐ fibreMean Q p m O (tupleOperator Q m i) := by
  have hn := Tuple.total_pos m one (le_trans hp (le_base_pw ha))
  exact tuple_fibre_trace hp hm ha hi (averageReader_commutant _ hn
    (class_fixedColumns _ (fibre_preserves hp hm ha)) (preserves_fibre hp hm ha op))

theorem tuple_table_trace (c : PTm 2) (x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] le one a)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    let T := tupleTable c Q m one x
    Γ ⊢[PRAAx] RationalMatrixAverages.test (tupleOperator p m (tupleBase Q p m i))
      (coarseRead Q p m T) (Tuple.total p m one) ≐ fibreMean Q p m T (tupleOperator Q m i) :=
  tuple_trace_of_commutant hp hm ha hi (tuple_preserves c m one x (le_trans hp (le_base_pw ha)))

#print axioms fibre_operator
#print axioms preserves_fibre
#print axioms tuple_trace_of_commutant
#print axioms tuple_table_trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
