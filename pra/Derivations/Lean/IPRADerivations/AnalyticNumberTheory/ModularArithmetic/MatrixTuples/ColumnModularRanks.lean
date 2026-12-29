import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedInverse

/-! # Tuple ranks of invertible matrices over residue rings

At one place a packed matrix with a left inverse has a tuple rank.
The two readings are inverse for every modulus at least two and
positive matrix order, including the prime powers at refined levels. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (valid_of_belongs belongs_of_valid)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open PackedRectangle (size frameTest frameInverse_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i X : PTm n}

theorem tupleWord_lt_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) (i : PTm n) :
    Γ ⊢[PRAAx] lt (tupleWord p m i) (size p m m) :=
  code_lt _ hp hm

theorem frameTuple_read_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) (hu : Γ ⊢[PRAAx] frameTest p m m X ≐ one) :
    Γ ⊢[PRAAx] tupleReads p m (frameTuple p m X) X := by
  have v := valid_of_belongs hp hm (packed_belongs hp hm (frameInverse_spec hu).andE₂)
  refine .andI (Tuple.index_lt hp v) ?_
  unfold tupleWord frameTuple
  ipra_rw [Tuple.code_index hp v] using [subst_code]
  exact code_matrix hp hm hx

theorem frameTuple_tupleWord_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] frameTuple p m (tupleWord p m i) ≐ i := by
  have e := matrix_code hp hm (belongs_of_valid hp (Tuple.code_valid hi)).andE₁
  unfold frameTuple tupleWord
  ipra_rw [e] using [Tuple.subst_index]
  exact Tuple.index_code hi

theorem tupleReads.index_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] tupleReads p m i X) :
    Γ ⊢[PRAAx] frameTuple p m X ≐ i :=
  (frameTuple_eq p m h.andE₂.eqSymm).eqTrans (frameTuple_tupleWord_modular hp hm h.andE₁)

#print axioms tupleWord_lt_modular
#print axioms frameTuple_read_modular
#print axioms frameTuple_tupleWord_modular
#print axioms tupleReads.index_modular

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
