import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueEntries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueSum

/-! # Reading a retained class as a point indicator

A discarded class and a singular residue both contribute zero.
Otherwise the matrix entry records the inverse tuple translation
of its row index. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 23200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open GaussianPolynomialDeterminantTerms (cell)
open RationalBlockTriangular (zeroMat_at)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i j : PTm n}

def pieceDelta (F : PTm 2) (p a m d y z W T k i j : PTm n) :=
  condVal (pieceBit F p a m d y z W T k)
    (residueDelta p m (pieceResidue p a m z k) i j) scalarZero

ipra_subst pieceDelta [subst_condVal,subst_pieceBit,subst_residueDelta,subst_pieceResidue,subst_scalarZero]

theorem pieceDelta_at (F : PTm 2) (a d y z W T k : PTm n)
    (hf : Γ ⊢[PRAAx] field p m) (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    let N := Tuple.total p m one
    let x := pieceData p a m d y z W T (unit p m) N (pairT p m)
    Γ ⊢[PRAAx] cell (inst2 (pieceBody F residueReader) k x) i j ≐
      pieceDelta F p a m d y z W T k i j := by
  refine (cell_congr (pieceBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl i) (.eqRefl j)).eqTrans ?_
  unfold pieceTerm pieceDelta
  ipra_cases (pieceBit_cases F p a m d y z W T k) as [off,on] with [hf,hi,hj]
  · exact ipra_chain [cell_congr (condVal_zero off) (.eqRefl _) (.eqRefl _),
      zeroMat_at _ _ _ _ hi hj,← condVal_zero off]
  · have e := mul_unit hf.andE₁ (pieceResidue_lt a m z k hf.andE₂.andE₂)
    have r := (congrInst2 residueReader e (.eqRefl (pairT p m))).eqTrans (residueReader_at _ _ _)
    exact ipra_chain [cell_congr ((condVal_one on).eqTrans r) (.eqRefl i) (.eqRefl j),
      residueAction_at _ hf hi hj,← condVal_one on]

#print axioms pieceDelta_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
