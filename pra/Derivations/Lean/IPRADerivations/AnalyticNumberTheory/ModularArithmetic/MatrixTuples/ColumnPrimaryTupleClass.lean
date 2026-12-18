import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTuple
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePermutation

/-! # Centrality of the unit-exponent packet in tuple order

Read the product of two tuple ranks on the survivor list. Conjugation
by the first matrix turns their product into the product in reverse
order. The signed class law therefore applies before rational scaling. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field belongs groupRank product product_congr product_assoc product_belongs
   rank_congr transportIndex reciprocal left_identity left_inverse word_rank
   toGroup subst_toGroup belongs_of_valid code_product)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W : PTm 2} {p N z A B i j : PTm n}

private theorem rotate (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N one A) (hb : Γ ⊢[PRAAx] belongs p N one B) :
    Γ ⊢[PRAAx] transportIndex p N one (reciprocal p N one A) A
      (groupRank p N one (product p N one A B)) ≐ groupRank p N one (product p N one B A) := by
  have hp := hf.andE₁
  have hn := hf.andE₂.andE₁
  have e := word_rank _ _ _ _ hf (product_belongs _ _ _ _ _ hf ha hb)
  refine rank_congr _ _ _ (product_congr _ _ _ ?_ (.eqRefl _))
  refine (product_congr _ _ _ (.eqRefl _) e.andE₂).eqTrans ?_
  refine (product_assoc _ _ _ _ _ _ hp hn).eqSymm.eqTrans ?_
  exact (product_congr _ _ _ (left_inverse _ _ _ _ hp hn ha.andE₁ ha.andE₂)
    (.eqRefl _)).eqTrans (left_identity _ _ _ _ hp hn hb.andE₁)

theorem packet_rotate (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] components D W p N z)
    (ha : Γ ⊢[PRAAx] belongs p N one A) (hb : Γ ⊢[PRAAx] belongs p N one B) :
    let c := packet D W
    let v := packetData p N z
    Γ ⊢[PRAAx] inst2 c (groupRank p N one (product p N one A B)) v ≐
      inst2 c (groupRank p N one (product p N one B A)) v :=
  (packet_class hf h ha (word_rank _ _ _ _ hf (product_belongs _ _ _ _ _ hf ha hb)).andE₁).eqSymm.eqTrans
    (congrInst2 _ (rotate hf ha hb) (.eqRefl _))

private theorem read_product (D W : PTm 2) (z : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    Γ ⊢[PRAAx] inst2 (tuplePacket D W)
      (inst2 (Tuple.permutation false) j (pairT i (Tuple.args p N one))) (tupleData p N z) ≐
      inst2 (packet D W) (groupRank p N one
        (product p N one (Tuple.code p N one i) (Tuple.code p N one j))) (packetData p N z) := by
  refine (tuplePacket_at _ _ _ _ _ _).eqTrans (congrInst2 _ ?_ (.eqRefl _))
  ipra_rw [Tuple.permutation_at] using [subst_toGroup]
  exact rank_congr _ _ _ ((Tuple.code_move false hf.andE₁ hi hj).eqTrans
    (code_product hf.andE₁ hf.andE₂.andE₁ (Tuple.code_valid hi) (Tuple.code_valid hj)))

theorem tuple_packet_rotate (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] components D W p N z)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    let c := tuplePacket D W
    let v := tupleData p N z
    let u := Tuple.args p N one
    Γ ⊢[PRAAx] inst2 c (inst2 (Tuple.permutation false) j (pairT i u)) v ≐
      inst2 c (inst2 (Tuple.permutation false) i (pairT j u)) v :=
  (read_product D W z hf hi hj).eqTrans
    ((packet_rotate hf h (belongs_of_valid hf.andE₁ (Tuple.code_valid hi))
      (belongs_of_valid hf.andE₁ (Tuple.code_valid hj))).eqTrans (read_product D W z hf hj hi).eqSymm)

#print axioms packet_rotate
#print axioms tuple_packet_rotate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
