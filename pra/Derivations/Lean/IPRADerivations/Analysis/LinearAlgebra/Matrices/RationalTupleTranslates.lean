import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedSpans
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedRank
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCartesian

/-! # Nested projectors from rational functions on matrix tuples

Read the relative tuple index using one axis of the simultaneous
enumeration. Its diagonal is the identity. Thus two scalar tests per
function suffice to build nested projectors of the required dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA

open_ipra
open Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i : PTm n}

namespace Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

theorem relative_self (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (total p d f)) :
    Γ ⊢[PRAAx] inst2 (permutation true) i (pairT i (args p d f)) ≐ zero := by
  have lt := Simultaneous.pairRank_lt hp hp hi (total_pos d f hp)
  have first := (Simultaneous.ranks_pair hp hp hi (total_pos d f hp)).andE₁
  have eq := (Simultaneous.leftRank_permutation true hp hp lt lt).eqSymm
  ipra_rw [first,Simultaneous.relative_self hp hp lt] at eq using
    [subst_inst2,Simultaneous.subst_leftRank]
  exact eq.eqTrans (Simultaneous.ranks_zero d f hp hp).andE₁

end Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

namespace Analysis.RationalTranslatedRank

open RationalIdempotentBasis (rank)
open RationalTensorPower (nested combined span combined_nested combined_rank span_rank)

theorem tuple_regular (d f : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] regular (Tuple.permutation false) (Tuple.permutation true)
      (Tuple.total p d f) (Tuple.args p d f) := by
  unfold regular
  ipra_enter [hi] with [hp] using [Tuple.subst_total,Tuple.subst_args]
  exact .andI (Tuple.permutes_ranks hp hi) (Tuple.relative_self hp hi)

def tupleTable (c : PTm 2) (p d f x : PTm n) :=
  translates (Tuple.permutation true) c (Tuple.total p d f) (Tuple.args p d f) x

def joint (c e : PTm 2) (p d f x y : PTm n) :=
  let m := Tuple.total p d f
  combined (tupleTable c p d f x) (tupleTable e p d f y) m m m

def part (e : PTm 2) (p d f y : PTm n) :=
  let m := Tuple.total p d f
  span (tupleTable e p d f y) m m

ipra_subst tupleTable [subst_translates,Tuple.subst_total,Tuple.subst_args]
ipra_subst joint [RationalTensorPower.subst_combined,subst_tupleTable,Tuple.subst_total]
ipra_subst part [RationalTensorPower.subst_span,subst_tupleTable,Tuple.subst_total]

theorem tuple_rank {c : PTm 2} {x a : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] budget c (Tuple.total p d f) x a) :
    Γ ⊢[PRAAx] le a (rank (tupleTable c p d f x) (Tuple.total p d f)) :=
  rank_bound (Tuple.total_pos d f hp) (tuple_regular d f hp) h

theorem tuple_projectors {c e : PTm 2} {x y a b : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (all : Γ ⊢[PRAAx] budget c (Tuple.total p d f) x a)
    (marked : Γ ⊢[PRAAx] budget e (Tuple.total p d f) y b) :
    let m := Tuple.total p d f
    let A := joint c e p d f x y
    let C := part e p d f y
    Γ ⊢[PRAAx] nested A C m ⋏ le a (rank A m) ⋏ le b (rank C m) :=
  .andI (combined_nested _ _ _ _ _) (.andI
    (le_trans (tuple_rank hp all) (combined_rank _ _ _ _ _))
    (le_congr (.eqRefl _) (span_rank _ _ _).eqSymm (tuple_rank hp marked)))

/-- Keep the entire ambient space and mark the span of translates
of a single function. Only the marked function requires a budget. -/
theorem full_part {c : PTm 2} {x b : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] budget c (Tuple.total p d f) x b) :
    let m := Tuple.total p d f
    let C := part c p d f x
    Γ ⊢[PRAAx] nested (RationalMatrixAlgebra.identityMat m) C m ⋏ le b (rank C m) := by
  intro m C
  have sub : Γ ⊢[PRAAx] RationalIndependentColumns.idempotent C m :=
    (RationalTensorPower.span_projector _ m m).andE₁
  exact .andI (.andI (RationalMatrixAlgebra.matMul_id_left _ _ _)
    (.andI sub (.andI (RationalMatrixAlgebra.matMul_id_left _ _ _)
      (RationalMatrixAlgebra.matMul_id_right _ _ _))))
    (le_congr (.eqRefl _) (span_rank _ _ _).eqSymm (tuple_rank hp h))

#print axioms full_part
#print axioms tuple_regular
#print axioms tuple_projectors

end Analysis.RationalTranslatedRank
end LeanProofs.IPRA
