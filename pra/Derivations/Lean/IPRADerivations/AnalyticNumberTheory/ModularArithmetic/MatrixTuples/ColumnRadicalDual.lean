import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockDualProduct

/-! # Block duality on tuple ranks and radical translates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size mul subst_mul

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t g g' X : PTm n}

def dualTuple (p N m t g : PTm n) := frameTuple p N (blockDual p N m t (tupleWord p N g))

ipra_subst dualTuple [subst_frameTuple,subst_blockDual,subst_tupleWord]

theorem dualTuple_read (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] lt (dualTuple p N m t g) (Tuple.total p N one) ⋏
      tupleWord p N (dualTuple p N m t g) ≐ blockDual p N m t (tupleWord p N g) :=
  frameTuple_read hf (blockDual_lt _ _ _ _ (le_trans Common.one_le_two hf.andE₁))
    (blockDual_frame hf.andE₁ hn (code_lt _ hf.andE₁ hf.andE₂.andE₁) (tupleWord_frame hf hg))

theorem radical_shear_code (X : PTm n) (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] tupleWord p N (radicalTuple p N m X) ≐ blockShear p N m t X := by
  have hm := le_congr (.eqRefl _) hn.eqSymm (le_add_right _ _)
  have r : Γ ⊢[PRAAx] tupleWord p N (radicalTuple p N m X) ≐ blockShear p N m (monus N m) X :=
    radical_tuple_code _ hf hm
  refine r.eqTrans ?_
  ipra_rw [hn,IPRA.add_comm m t,add_monus] using [subst_blockShear]

theorem radical_product_dual (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hg' : Γ ⊢[PRAAx] lt g' (Tuple.total p N one))
    (e : Γ ⊢[PRAAx] tupleWord p N g' ≐ blockDual p N m t (tupleWord p N g))
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    let f := Tuple.permutation false
    let u := Tuple.args p N one
    let Y := transpose p m t X
    Γ ⊢[PRAAx] tupleWord p N (inst2 f g' (pairT (radicalTuple p N t Y) u)) ≐
      blockDual p N m t (tupleWord p N (inst2 f (radicalTuple p N m X) (pairT g u))) := by
  have a := hn.eqTrans (IPRA.add_comm _ _)
  have hm := le_congr (.eqRefl _) hn.eqSymm (le_add_right _ _)
  have ht := le_congr (.eqRefl _) hn.eqSymm (le_add_left _ _)
  have l := (tupleWord_product hf (radical_tuple_lt (transpose p m t X) hf ht) hg').eqTrans
    (mul_eq _ _ _ _ (radical_shear_code _ hf a) e)
  have r := (tupleWord_product hf hg (radical_tuple_lt X hf hm)).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) (radical_shear_code _ hf hn))
  exact l.eqTrans ((blockDual_eq _ _ _ _ r).eqTrans ((blockDual_product _ _ hf.andE₁ hn).eqTrans
    (mul_eq _ _ _ _ (blockDual_shear hf.andE₁ hn hx) (.eqRefl _)))).eqSymm

#print axioms dualTuple_read
#print axioms radical_shear_code
#print axioms radical_product_dual

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
