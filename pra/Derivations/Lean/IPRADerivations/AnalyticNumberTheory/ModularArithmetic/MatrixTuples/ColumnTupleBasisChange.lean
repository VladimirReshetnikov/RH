import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMul
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisProduct

/-! # Reading products of packed changes of basis as tuple products

The tuple enumeration reads both directions of a basis change.
A product of reads is again a read, even when the factors come
from different enumerations of the same group. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open PackedRectangle (size frameTest frameTest_of frameTest_mul basisChange basisChange_reverse blockShear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m b K L X Y i j : PTm n}

def tupleReads (p m i X : PTm n) :=
  lt i (Tuple.total p m one) ⋏ tupleWord p m i ≐ X

ipra_subst tupleReads [Tuple.subst_total,subst_tupleWord]

theorem basisTuple_read (hf : Γ ⊢[PRAAx] field p m) (h : Γ ⊢[PRAAx] basisChange p m K L) :
    Γ ⊢[PRAAx] tupleReads p m (frameTuple p m K) K ⋏ tupleReads p m (frameTuple p m L) L :=
  .andI (frameTuple_read hf h.andE₁ (frameTest_of h.andE₂.andE₁ h.andE₂.andE₂))
    (frameTuple_read hf h.andE₂.andE₁ (frameTest_of h.andE₁ (basisChange_reverse hf.andE₁ h)))

theorem tupleReads.radical (R : PTm n) (hf : Γ ⊢[PRAAx] field p m) (hb : Γ ⊢[PRAAx] le b m) :
    Γ ⊢[PRAAx] tupleReads p m (radicalTuple p m b R) (blockShear p m b (monus m b) R) :=
  .andI (radical_tuple_lt R hf hb) (radical_tuple_code R hf hb)

theorem tupleReads.mul (hf : Γ ⊢[PRAAx] field p m)
    (hx : Γ ⊢[PRAAx] tupleReads p m i X) (hy : Γ ⊢[PRAAx] tupleReads p m j Y) :
    Γ ⊢[PRAAx] tupleReads p m (tupleMul p m i j) (PackedRectangle.mul p m m m X Y) :=
  .andI (tupleMul_lt hf hx.andE₁ hy.andE₁) ((tupleWord_product hf hx.andE₁ hy.andE₁).eqTrans
    (PackedRectangle.mul_eq _ _ _ _ hx.andE₂ hy.andE₂))

theorem tupleReads.index (hf : Γ ⊢[PRAAx] field p m) (h : Γ ⊢[PRAAx] tupleReads p m i X) :
    Γ ⊢[PRAAx] frameTuple p m X ≐ i :=
  (frameTuple_eq p m h.andE₂.eqSymm).eqTrans (frameTuple_tupleWord hf h.andE₁)

theorem frameTuple_mul (hf : Γ ⊢[PRAAx] field p m)
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) (tx : Γ ⊢[PRAAx] frameTest p m m X ≐ one)
    (hy : Γ ⊢[PRAAx] lt Y (size p m m)) (ty : Γ ⊢[PRAAx] frameTest p m m Y ≐ one) :
    Γ ⊢[PRAAx] frameTuple p m (PackedRectangle.mul p m m m X Y) ≐
      tupleMul p m (frameTuple p m X) (frameTuple p m Y) := by
  have a := frameTuple_read hf (PackedRectangle.mul_lt _ _ _ _ _ (le_trans Common.one_le_two hf.andE₁))
    (frameTest_mul hf.andE₁ hy tx ty)
  have b := tupleReads.mul hf (frameTuple_read hf hx tx) (frameTuple_read hf hy ty)
  exact tupleWord_injective hf a.andE₁ b.andE₁ (a.andE₂.eqTrans b.andE₂.eqSymm)

#print axioms basisTuple_read
#print axioms tupleReads.radical
#print axioms tupleReads.mul
#print axioms tupleReads.index
#print axioms frameTuple_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
