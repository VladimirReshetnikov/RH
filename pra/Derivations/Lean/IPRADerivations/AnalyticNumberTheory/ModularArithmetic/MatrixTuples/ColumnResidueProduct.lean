import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueEntries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleEntryProduct

/-! # Reading residue entries by ordinary packed multiplication

An entry tests whether X sends the column word to the row word.
For singular X the product stays singular, so it cannot be a row
word. The product test therefore covers all packed inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open PackedRectangle (size mul mul_eq frameTest frameTest_cases frameTest_singular_right subst_frameTest)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalMatrixAlgebra (condVal condVal_zero condVal_one condVal_congr isEq isEq_congr isEq_of_ne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m X i j : PTm n}

theorem singular_product_ne_tupleWord (Y : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hz : Γ ⊢[PRAAx] frameTest p m m X ≐ zero) (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] neg (mul p m m m X Y ≐ tupleWord p m i) := by
  have bad := frameTest_singular_right Y hf.andE₁ hz
  have good := tupleWord_frame hf hi
  ipra_enter [e] with [bad,good]
  ipra_rw [e] at bad using [subst_frameTest]
  exact one_ne_zero _ (good.eqSymm.eqTrans bad)

theorem residueDelta_product (hf : Γ ⊢[PRAAx] field p m) (hx : Γ ⊢[PRAAx] lt X (size p m m))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] residueDelta p m X i j ≐
      condVal (isEq (mul p m m m X (tupleWord p m j)) (tupleWord p m i)) scalarOne scalarZero := by
  unfold residueDelta
  ipra_cases (frameTest_cases p m m X) as [bad,good] with [hf,hx,hi,hj]
  · have miss := singular_product_ne_tupleWord (tupleWord p m j) hf bad hi
    exact (condVal_zero bad).eqTrans (condVal_zero (isEq_of_ne miss)).eqSymm
  have read := frameTuple_read hf hx good
  have prod := tupleEntry_product hf read.andE₁ hi hj
  have e := prod.eqTrans (isEq_congr (mul_eq _ _ _ _ read.andE₂ (.eqRefl _)) (.eqRefl _))
  exact (condVal_one good).eqTrans (condVal_congr e (.eqRefl _) (.eqRefl _))

#print axioms singular_product_ne_tupleWord
#print axioms residueDelta_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
