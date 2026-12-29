import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularRanks

/-! # Multiplication of packed tuple words at arbitrary moduli

To read a product it suffices to decode the second operand and
apply the prefix product law to the entire column range. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (belongs_of_valid code_product product_congr)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i j X Y : PTm n}

theorem tupleMul_lt_modular (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] lt (tupleMul p m i j) (Tuple.total p m one) :=
  range_at _ _ _ _ (Tuple.permutes_ranks hp hi).andE₁ hj

theorem tupleWord_mul_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] tupleWord p m (tupleMul p m i j) ≐
      PackedRectangle.mul p m m m (tupleWord p m i) (tupleWord p m j) := by
  have vi := Tuple.code_valid hi
  have vj := Tuple.code_valid hj
  have e := matrix_code hp hm (belongs_of_valid hp vj).andE₁
  unfold tupleMul tupleWord
  ipra_rw [Tuple.permutation_at,Tuple.code_move false hp hi hj,code_product hp hm vi vj]
    using [subst_code,Tuple.subst_code]
  refine (rem_of_lt (Valuation.pw_pos' (Valuation.pw_pos' (Common.pos_of_two_le hp) m) m)
    (code_lt _ hp hm)).eqSymm.eqTrans ?_
  exact (initial_congr _ _ _ (product_congr _ _ _ (.eqRefl _) e.eqSymm)).eqTrans
    (packed_product_left _ hp hm (le_refl _) (belongs_of_valid hp vi).andE₁)

theorem tupleReads.mul_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] tupleReads p m i X) (hy : Γ ⊢[PRAAx] tupleReads p m j Y) :
    Γ ⊢[PRAAx] tupleReads p m (tupleMul p m i j) (PackedRectangle.mul p m m m X Y) :=
  .andI (tupleMul_lt_modular hp hx.andE₁ hy.andE₁) ((tupleWord_mul_modular hp hm hx.andE₁ hy.andE₁).eqTrans
    (PackedRectangle.mul_eq _ _ _ _ hx.andE₂ hy.andE₂))

#print axioms tupleMul_lt_modular
#print axioms tupleWord_mul_modular
#print axioms tupleReads.mul_modular

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
