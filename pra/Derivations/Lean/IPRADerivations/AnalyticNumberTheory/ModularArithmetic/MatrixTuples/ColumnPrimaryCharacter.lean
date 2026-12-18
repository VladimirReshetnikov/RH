import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTupleClass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryLabels
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleClassDiagonals

/-! # Reading the canonical packet from regular translates -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis.RationalTranslatedRank
  (central centralRow tupleAction tupleTable tuple_diagonals)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (translatedDiagonals)
open LeanProofs.IPRA.Analysis.RationalArgmin (subst_rationalEq)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W : PTm 2} {p N z : PTm n}

theorem tuple_central (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] central (tuplePacket D W) (Tuple.total p N one) (Tuple.args p N one) (tupleData p N z) := by
  unfold central centralRow
  ipra_enter [hi,hj] with [hf,h] using [subst_field,subst_components,Tuple.subst_total,
    Tuple.subst_args,subst_tupleData,subst_inst2,subst_rationalEq]
  exact rationalEq_of_eq (tuple_packet_rotate hf h hi hj)

theorem canonical_diagonals (hf : Γ ⊢[PRAAx] field p N) :
    let c := tuplePacket degreeCode lowerCode
    let v := tupleData p N (canonicalData p N)
    let m := Tuple.total p N one
    Γ ⊢[PRAAx] translatedDiagonals tupleAction c (tupleTable c p N one v) m m
      (pairT m (Tuple.args p N one)) v :=
  tuple_diagonals hf.andE₁ (tuple_central hf (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁)

#print axioms tuple_central
#print axioms canonical_diagonals

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
