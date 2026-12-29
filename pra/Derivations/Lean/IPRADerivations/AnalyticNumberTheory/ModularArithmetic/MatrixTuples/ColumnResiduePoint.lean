import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightUnits

/-! # The residue selected by a single entry

For bounded row and column indices the entry selects exactly the
packed quotient of their words. At the identity row this is the
inverse of the column word. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open PackedRectangle (size mul mul_eq mul_restore frameInverse frameInverse_spec
  unit unit_mul mul_unit basisChange_unit)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalMatrixAlgebra (condVal condVal_congr isEq isEq_congr isEq_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m X i j : PTm n}

def tupleDual (p m j : PTm n) := frameInverse p m m (tupleWord p m j)

ipra_subst tupleDual [PackedRectangle.subst_frameInverse,subst_tupleWord]

theorem tupleDual_spec (hf : Γ ⊢[PRAAx] field p m) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] PackedRectangle.basisChange p m (tupleWord p m j) (tupleDual p m j) :=
  .andI (code_lt _ hf.andE₁ hf.andE₂.andE₁) (frameInverse_spec (tupleWord_frame hf hj))

theorem residueDelta_point (hf : Γ ⊢[PRAAx] field p m) (hx : Γ ⊢[PRAAx] lt X (size p m m))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] residueDelta p m X i j ≐
      condVal (isEq X (mul p m m m (tupleWord p m i) (tupleDual p m j))) scalarOne scalarZero := by
  have bj := tupleDual_spec hf hj
  have a := mul_restore hf.andE₁ (PackedRectangle.basisChange_reverse hf.andE₁ bj) hx
  have b := mul_restore hf.andE₁ bj.andE₂.andE₂ (tupleDual_spec hf hi).andE₁
  refine (residueDelta_product hf hx hi hj).eqTrans (condVal_congr (isEq_ext ?_ ?_) (.eqRefl _) (.eqRefl _))
  · ipra_enter [e] with [a]
    exact a.eqSymm.eqTrans (mul_eq _ _ _ _ e (.eqRefl _))
  · ipra_enter [e] with [b]
    exact (mul_eq _ _ _ _ e (.eqRefl _)).eqTrans b

theorem residueDelta_unit_row (hf : Γ ⊢[PRAAx] field p m) (hx : Γ ⊢[PRAAx] lt X (size p m m))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] residueDelta p m X (frameTuple p m (unit p m)) j ≐
      condVal (isEq X (tupleDual p m j)) scalarOne scalarZero := by
  have h := (basisTuple_read hf (basisChange_unit m hf.andE₁)).andE₁
  have e := (mul_eq p m m m h.andE₂ (.eqRefl (tupleDual p m j))).eqTrans
    (unit_mul hf.andE₁ (tupleDual_spec hf hj).andE₂.andE₁)
  exact (residueDelta_point hf hx h.andE₁ hj).eqTrans
    (condVal_congr (isEq_congr (.eqRefl X) e) (.eqRefl _) (.eqRefl _))

theorem residueDelta_unit_column (hf : Γ ⊢[PRAAx] field p m) (hx : Γ ⊢[PRAAx] lt X (size p m m))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] residueDelta p m X i (frameTuple p m (unit p m)) ≐
      condVal (isEq X (tupleWord p m i)) scalarOne scalarZero := by
  have h := (basisTuple_read hf (basisChange_unit m hf.andE₁)).andE₁
  have e := (mul_eq p m m m (.eqRefl X) h.andE₂).eqTrans (mul_unit hf.andE₁ hx)
  exact (residueDelta_product hf hx hi h.andE₁).eqTrans
    (condVal_congr (isEq_congr e (.eqRefl _)) (.eqRefl _) (.eqRefl _))

#print axioms tupleDual_spec
#print axioms residueDelta_point
#print axioms residueDelta_unit_row
#print axioms residueDelta_unit_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
