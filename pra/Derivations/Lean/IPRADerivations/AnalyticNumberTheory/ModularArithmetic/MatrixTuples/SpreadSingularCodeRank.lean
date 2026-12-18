import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularTupleValid
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularReindex
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCardinality

/-! # Identifying the ranks in the two matrix tuple enumerations

The enumerations use different ways to put the neutral element first.
Reading the underlying matrix tuple and ranking it in the other list
gives inverse permutations fixing zero. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds size_eq)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (of_embeddings)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i : PTm n}

def toGroup (p d f i : PTm n) := groupRank p d f (Tuple.code p d f i)
def toTuple (p d f i : PTm n) := Tuple.index p d f (groupWord p d f i)

ipra_subst toGroup [subst_groupRank,Tuple.subst_code]
ipra_subst toTuple [Tuple.subst_index,subst_groupWord]

theorem toGroup_read (h : Γ ⊢[PRAAx] field p d) (hi : Γ ⊢[PRAAx] lt i (Tuple.total p d f)) :
    Γ ⊢[PRAAx] lt (toGroup p d f i) (survivors p d f) ⋏
      groupWord p d f (toGroup p d f i) ≐ Tuple.code p d f i :=
  word_rank _ _ _ _ h (belongs_of_valid h.andE₁ (Tuple.code_valid hi))

theorem toTuple_read (h : Γ ⊢[PRAAx] field p d) (hi : Γ ⊢[PRAAx] lt i (survivors p d f)) :
    Γ ⊢[PRAAx] lt (toTuple p d f i) (Tuple.total p d f) ⋏
      Tuple.code p d f (toTuple p d f i) ≐ groupWord p d f i := by
  have v := valid_of_belongs h.andE₁ h.andE₂.andE₁ (word_belongs _ _ _ _ h hi)
  exact .andI (Tuple.index_lt h.andE₁ v) (Tuple.code_index h.andE₁ v)

theorem tuple_group (h : Γ ⊢[PRAAx] field p d) (hi : Γ ⊢[PRAAx] lt i (Tuple.total p d f)) :
    Γ ⊢[PRAAx] toTuple p d f (toGroup p d f i) ≐ i := by
  unfold toTuple
  ipra_rw [(toGroup_read h hi).andE₂] using [Tuple.subst_index]
  exact Tuple.index_code hi

theorem group_tuple (h : Γ ⊢[PRAAx] field p d) (hi : Γ ⊢[PRAAx] lt i (survivors p d f)) :
    Γ ⊢[PRAAx] toGroup p d f (toTuple p d f i) ≐ i :=
  (rank_congr _ _ _ (toTuple_read h hi).andE₂).eqTrans (rank_word _ _ _ _ h hi)

theorem toTuple_zero (f : PTm n) (h : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] toTuple p d f zero ≐ zero := by
  unfold toTuple
  ipra_rw [first_word _ _ _ h,← code_identity f h.andE₁ h.andE₂.andE₁] using [Tuple.subst_index]
  exact Tuple.index_origin _ _ _

theorem toGroup_zero (f : PTm n) (h : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] toGroup p d f zero ≐ zero := by
  have e := group_tuple h (nonempty _ _ f h)
  ipra_rw [toTuple_zero _ h] at e using [subst_toGroup]
  exact e

def toGroupBody : PTm 2 :=
  toGroup (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def toTupleBody : PTm 2 :=
  toTuple (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem toGroup_at (p d f i : PTm n) :
    Γ ⊢[PRAAx] inst2 toGroupBody i (Tuple.args p d f) ≐ toGroup p d f i := by
  ipra_eval [toGroupBody,Tuple.args,subst_toGroup]

theorem toTuple_at (p d f i : PTm n) :
    Γ ⊢[PRAAx] inst2 toTupleBody i (Tuple.args p d f) ≐ toTuple p d f i := by
  ipra_eval [toTupleBody,Tuple.args,subst_toTuple]

theorem group_embedding (f : PTm n) (h : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] embeds toGroupBody toTupleBody (Tuple.total p d f) (survivors p d f)
      (Tuple.args p d f) := by
  unfold embeds
  ipra_enter [hi] with [h] using [subst_field,Tuple.subst_total,subst_survivors,Tuple.subst_args,subst_inst2]
  ipra_rw [toGroup_at,toTuple_at] using [subst_inst2]
  exact .andI (toGroup_read h hi).andE₁ (tuple_group h hi)

theorem tuple_embedding (f : PTm n) (h : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] embeds toTupleBody toGroupBody (survivors p d f) (Tuple.total p d f)
      (Tuple.args p d f) := by
  unfold embeds
  ipra_enter [hi] with [h] using [subst_field,Tuple.subst_total,subst_survivors,Tuple.subst_args,subst_inst2]
  ipra_rw [toTuple_at,toGroup_at] using [subst_inst2]
  exact .andI (toTuple_read h hi).andE₁ (group_tuple h hi)

theorem tuple_total (f : PTm n) (h : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] Tuple.total p d f ≐ survivors p d f :=
  size_eq (group_embedding f h) (tuple_embedding f h)

theorem tuple_permutation (f : PTm n) (h : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Analysis.RationalPermutationSum.permutes toGroupBody toTupleBody
      (Tuple.total p d f) (Tuple.args p d f) :=
  of_embeddings (group_embedding f h) (tuple_embedding f h)

theorem simultaneous_total (f : PTm n) {q : PTm n}
    (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d) :
    Γ ⊢[PRAAx] Simultaneous.total q p d f ≐ survivors q d f * survivors p d f :=
  (Simultaneous.total_product d f hq.andE₁ hp.andE₁).eqTrans
    (congrMul (tuple_total f hq) (tuple_total f hp))

#print axioms toGroup_zero
#print axioms tuple_permutation
#print axioms simultaneous_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
