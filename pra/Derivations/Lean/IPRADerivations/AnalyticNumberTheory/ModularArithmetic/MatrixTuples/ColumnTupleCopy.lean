import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleRecovery

/-! # Copying tuple coordinates along reduction

Sampling a lifted representative recovers the copied value.
Translation of the copy acts through the reduced tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalCoordinateProjection (rows_section rows_quotient_intertwine)
open RationalMatrixAlgebra (matEq matMul identityMat subst_matEq subst_matMul)
open RationalTranslatedRank (tuple_action_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q m a i : PTm n}

theorem tupleCopy_left (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) :
    let Q := pw p a
    let N := Tuple.total Q m one
    let d := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (matMul (tupleSample Q p m) (tupleCopy Q p m) d N d) (identityMat d) d d :=
  rows_section (tupleBase_embeds hp hm ha)

theorem tupleCopy_action (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total Q m one)) :
    let N := Tuple.total Q m one
    let d := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (matMul (tupleOperator Q m i) (tupleCopy Q p m) N N d)
      (matMul (tupleCopy Q p m) (tupleOperator p m (tupleBase Q p m i)) N d d) N d := by
  dsimp only [tupleOperator]
  ipra_rw* [tuple_action_at] using [subst_matEq,subst_matMul]
  exact rows_quotient_intertwine (tupleBase_quotient hp hQ hm hd hi)

#print axioms tupleCopy_left
#print axioms tupleCopy_action

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
