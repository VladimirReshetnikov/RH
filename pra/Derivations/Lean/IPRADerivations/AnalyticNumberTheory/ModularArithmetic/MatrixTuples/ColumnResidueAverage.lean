import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueTest

/-! # The row space of an averaged residue test

Every column, whether retained or discarded, lies in the rows of
the same translate. Its width and right factor depend only on the
piece. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 25300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open Primes (prime)
open GaussianRationalFubini (columnBody)
open RationalInnerInverse (inRows subst_inRows inRows_of_matEq inRows_zero inRows_matAvg eachInRows)
open RationalMatrixAlgebra
open RationalMatrixAverages (columnAverages columnAverages_at)
open RationalMatrixFamilies (totalsData)
open RationalSignedPairing (moved)
open RationalTranslatedRank (tupleAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m d y z W T j : PTm n}

def residueTestData (p a m d y z W T : PTm n) :=
  pieceData p a m d y z W T zero (Tuple.total p m one) (pairT p m)

def residueTranslate (p a m z : PTm n) :=
  radicalTranslate p m (shearCandidateWidth p a (a+one) m z) (residueRight p a m z)

ipra_subst residueTestData [subst_pieceData,Tuple.subst_total,subst_pairT]
ipra_subst residueTranslate [subst_radicalTranslate,subst_shearCandidateWidth,subst_residueRight,subst_ap2]

theorem residue_factors (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] field p m)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    let N := Tuple.total p m one
    let b := shearCandidateWidth p a (a+one) m z
    let B := columnBody (pieceArray F residueReader)
    let Y := pairT j (residueTestData p a m d y z W T)
    Γ ⊢[PRAAx] RationalMatrixAverages.factors (moved radicalTupleAt tupleAction) B (residueLeft p a m z j)
      (tupleOperator p m (residueRight p a m z)) N N (pieceLabelCount p a m z)
      (radicalOperatorData p m b) Y := by
  dsimp only [RationalMatrixAverages.factors]
  ipra_enter [hr] with [hp,hf,h] using [Fermat.subst_prime,subst_field,subst_pieceClass,
    Tuple.subst_total,subst_pieceLabelCount,subst_matEq,subst_matMul,subst_inst2,subst_pairT,
    subst_residueLeft,subst_tupleOperator,subst_residueRight,subst_radicalOperatorData,
    subst_shearCandidateWidth,subst_ap2,subst_residueTestData]
  ipra_rw [radicalOperator_at _ _ _ _,fst_pair _ _,snd_pair _ _]
    using [subst_matEq,subst_matMul,subst_inst3]
  exact matEq_symm (matEq_trans (matEq_of_eq (pieceArray_at _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    (residueTerm_hit hp hf h hr))

theorem residue_column_rows (F : PTm 2) (a d y z W T j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] field p m) :
    let N := Tuple.total p m one
    let x := totalsData (pieceLabelCount p a m z) N (residueTestData p a m d y z W T)
    Γ ⊢[PRAAx] inRows (residueTranslate p a m z)
      (inst2 (columnAverages (pieceArray F residueReader)) j x) N N N := by
  dsimp only
  ipra_rw [columnAverages_at _ _ _ _ _] using [subst_inRows]
  ipra_cases (pieceBit_cases F p a m d y z W T j) as [off,on] with [hp,hf]
  · apply inRows_matAvg
    unfold eachInRows
    ipra_enter [_hr] with [off] using [subst_pieceBit,subst_inRows,subst_inst2,subst_pairT,
      subst_residueTestData,subst_residueTranslate,Tuple.subst_total,subst_pieceLabelCount]
    ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_inRows,subst_inst3]
    exact inRows_of_matEq (matEq_of_eq ((pieceArray_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      (residueTerm_miss _ off))) (inRows_zero _ _ _ _)
  · have h := (pieceBit_iff F p a m d y z W T j).iffMp on
    exact radicalAverage_rows (residue_factors hp hf h)

#print axioms residue_factors
#print axioms residue_column_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
