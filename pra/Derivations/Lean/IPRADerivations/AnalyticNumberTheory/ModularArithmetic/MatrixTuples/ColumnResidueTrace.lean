import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueEntrySum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResiduePoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPointOperator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceWeightedMatch

/-! # A residue entry is the trace of a restricted operator

Compute the requested residue from the row and column. Sum the
deep actions above this residue within the piece and pair the
result with the outside operator. This gives the entry exactly.
The action and commutation laws enter only in the row space proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 28200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_commutative multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matMul subst_matMul condVal_congr)
open RationalMatrixAverages (weightedTraceMatch weighted_trace_of_match)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_mul_cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i j : PTm n}

theorem pieceDelta_point (F : PTm 2) (a d y z W T k : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] pieceDelta F p a m d y z W T k i j ≐
      pointWeight F p a m d y z W T (mul p m m m (tupleWord p m i) (tupleDual p m j)) k :=
  condVal_congr (.eqRefl _) (residueDelta_point hf (pieceResidue_lt a m z k hf.andE₂.andE₂) hi hj)
    (.eqRefl _)

theorem residueSum_trace (F V : PTm 2) (a d y z W T O s u : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    let X := mul p m m m (tupleWord p m i) (tupleDual p m j)
    Γ ⊢[PRAAx] cell (residueSum F V p a m d y z W T O s u) i j ≐
      matTrace (matMul (pointOperator F V p a m d y z W T X s u) O s s s) s := by
  refine (residueSum_at F V _ _ _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine Prf.eqSymm (weighted_trace_of_match ?_)
  unfold weightedTraceMatch
  ipra_enter [hk] with [hf,hi,hj] using [subst_field,Tuple.subst_total,subst_size,subst_pieceModulus,
    subst_rationalEq,subst_multiply,subst_inst2,subst_matTrace,subst_matMul,subst_pointData,
    PackedRectangle.subst_mul,subst_tupleWord,subst_tupleDual,subst_residueEntryData]
  apply rationalEq_of_eq
  exact ipra_chain [multiply_commutative _ _,
    multiply_congr (matTrace_mul_cyclic _ _ _ _) ((pointWeights_at F _ _ _ _ _ _ _ _ _ _).eqTrans
      (pieceDelta_point F _ _ _ _ _ _ _ hf hi hj).eqSymm),
    ← residueEntry_at F V _ _ _ _ _ _ _ _ hf hi hj hk]

theorem residueSum_unit_trace (F V : PTm 2) (a d y z W T O s u : PTm n)
    (hf : Γ ⊢[PRAAx] field p m) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] cell (residueSum F V p a m d y z W T O s u) (frameTuple p m (unit p m)) j ≐
      matTrace (matMul (pointOperator F V p a m d y z W T (tupleDual p m j) s u) O s s s) s := by
  have h := (basisTuple_read hf (basisChange_unit m hf.andE₁)).andE₁
  have e := (mul_eq p m m m h.andE₂ (.eqRefl (tupleDual p m j))).eqTrans
    (unit_mul hf.andE₁ (tupleDual_spec hf hj).andE₂.andE₁)
  refine (residueSum_trace F V a d y z W T O s u hf h.andE₁ hj).eqTrans ?_
  ipra_rw [e] using [subst_matTrace,subst_matMul,subst_pointOperator]

#print axioms pieceDelta_point
#print axioms residueSum_trace
#print axioms residueSum_unit_trace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
