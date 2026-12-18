import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedSimilarity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeRank
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePermutation

/-! # The block radical as an additive family in the tuple group -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field toTuple subst_toTuple toTuple_read belongs_of_valid code_product product_belongs)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b Y : PTm n}

def radicalTuple (p N b X : PTm n) := toTuple p N one (radicalRank p N b X)

def radicalTupleAt : PTm 2 :=
  radicalTuple (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

ipra_subst radicalTuple [subst_toTuple,subst_radicalRank]

theorem radicalTuple_at (p N b X : PTm n) :
    Γ ⊢[PRAAx] inst2 radicalTupleAt X (radicalData p N b) ≐ radicalTuple p N b X := by
  ipra_eval [radicalTupleAt,radicalData,subst_radicalTuple]

theorem radical_tuple_lt (X : PTm n) (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] lt (radicalTuple p N b X) (Tuple.total p N one) :=
  (toTuple_read hf (radical_rank X hf hb).andE₁).andE₁

theorem radical_tuple_code (X : PTm n) (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] code p N (Tuple.code p N one (radicalTuple p N b X)) ≐ radicalCode p N b X := by
  have h := radical_rank X hf hb
  unfold radicalTuple
  ipra_rw [(toTuple_read hf h.andE₁).andE₂] using [subst_code]
  exact h.andE₂

private theorem index_eq {A B : PTm n} (p N : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] Tuple.index p N one A ≐ Tuple.index p N one B := by
  ipra_rw [e] using [Tuple.subst_index]

theorem radical_tuple_product (X : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le b N) (hy : Γ ⊢[PRAAx] lt Y (PackedRectangle.size p b (monus N b))) :
    Γ ⊢[PRAAx] radicalTuple p N b (PackedRectangle.add p b (monus N b) Y X) ≐
      inst2 (Tuple.permutation false) (radicalTuple p N b Y)
        (pairT (radicalTuple p N b X) (Tuple.args p N one)) := by
  let Z := PackedRectangle.add p b (monus N b) Y X
  have vx := Tuple.code_valid (radical_tuple_lt X hf hb)
  have vy := Tuple.code_valid (radical_tuple_lt Y hf hb)
  have hz := radical_tuple_lt Z hf hb
  have bx := belongs_of_valid hf.andE₁ vx
  have by' := belongs_of_valid hf.andE₁ vy
  have bz := belongs_of_valid hf.andE₁ (Tuple.code_valid hz)
  have bp := product_belongs _ _ _ _ _ hf bx by'
  have e := (packed_product hf bx by').eqTrans ((PackedRectangle.mul_eq _ _ _ _
    (radical_tuple_code X hf hb) (radical_tuple_code Y hf hb)).eqTrans
    (radical_product X hf.andE₁ hb hy))
  have z := (rem_of_lt (pw_pos' (pw_pos' (Common.pos_of_two_le hf.andE₁) N) N)
    (code_lt (Tuple.code p N one (radicalTuple p N b Z)) hf.andE₁
    hf.andE₂.andE₁)).eqTrans (radical_tuple_code Z hf hb)
  have h := initial_full hf bz.andE₁ bp.andE₁ (z.eqTrans e.eqSymm)
  have i := index_eq p N (h.eqTrans (code_product hf.andE₁ hf.andE₂.andE₁ vx vy).eqSymm)
  exact (Tuple.index_code hz).eqSymm.eqTrans (i.eqTrans
    (Tuple.permutation_at false p N one (radicalTuple p N b X) (radicalTuple p N b Y)).eqSymm)

#print axioms radicalTuple_at
#print axioms radical_tuple_lt
#print axioms radical_tuple_code
#print axioms radical_tuple_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
