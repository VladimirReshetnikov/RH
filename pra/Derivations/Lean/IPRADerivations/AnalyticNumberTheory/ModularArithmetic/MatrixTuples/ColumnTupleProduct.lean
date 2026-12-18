import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimary
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeRank
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePermutation

/-! # The packed matrix of a one-place tuple product -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field toGroup toGroup_read belongs_of_valid code_product)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open PackedRectangle (mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i j : PTm n}

def tupleWord (p N i : PTm n) := code p N (Tuple.code p N one i)

ipra_subst tupleWord [subst_code,Tuple.subst_code]

theorem tupleWord_read (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) :
    Γ ⊢[PRAAx] packedWord p N (toGroup p N one i) ≐ tupleWord p N i := by
  unfold packedWord tupleWord
  ipra_rw [(toGroup_read hf hi).andE₂] using [subst_code]

private theorem pack_congr {A B : PTm n} (p N : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] code p N A ≐ code p N B := by
  ipra_rw [h] using [subst_code]

theorem tupleWord_product (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    Γ ⊢[PRAAx] tupleWord p N (inst2 (Tuple.permutation false) j (pairT i (Tuple.args p N one))) ≐
      mul p N N N (tupleWord p N i) (tupleWord p N j) := by
  have hp := hf.andE₁
  have hn := hf.andE₂.andE₁
  have vi := Tuple.code_valid hi
  have vj := Tuple.code_valid hj
  ipra_rw [Tuple.permutation_at] using [subst_tupleWord]
  refine (pack_congr _ _ ((Tuple.code_move false hp hi hj).eqTrans (code_product hp hn vi vj))).eqTrans ?_
  have u := packed_product hf (belongs_of_valid hp vi) (belongs_of_valid hp vj)
  exact (rem_of_lt (pw_pos' (pw_pos' (Common.pos_of_two_le hp) N) N)
    (code_lt _ hp hn)).eqSymm.eqTrans u

#print axioms tupleWord_read
#print axioms tupleWord_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
