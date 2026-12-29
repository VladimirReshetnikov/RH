import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueList
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleBasisChange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSingleRowSum

/-! # Passing from scalar residue identities to a row test

Each column of a given row may be identified with a scalar sum.
The index set and data are fixed across the columns. We test the
identity row of each summand, so its column variable is read in
inverse order in the underlying group. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 20800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (unit subst_unit basisChange_unit)
open RationalInnerInverse (inRows singleRowSum subst_singleRowSum inRows_singleRowSum)
open RationalMatrixAverages (weightedEntryBody weightedEntryData subst_weightedEntryData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2} {p m N x D : PTm n}

def residueRow (F V H : PTm 2) (p m N x D : PTm n) :=
  residueList F V H p m N x ⋏
    singleRowSum (residueScalar H) (residueMatrices F V H) N x (pairT (pairT p m) x)
      (frameTuple p m (unit p m)) D (Tuple.total p m one)

ipra_subst residueRow [subst_residueList,subst_singleRowSum,subst_pairT,subst_frameTuple,subst_unit,
  Tuple.subst_total]

theorem residueRow_rows (hf : Γ ⊢[PRAAx] field p m) (h : Γ ⊢[PRAAx] residueRow F V H p m N x D) :
    let M := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) D M M one :=
  inRows_singleRowSum (basisTuple_read hf (basisChange_unit m hf.andE₁)).andE₁.andE₁
    (residueList_rows hf h.andE₁) h.andE₂

def residueRowTerm (F V H : PTm 2) :=
  weightedEntryBody (residueScalar H) (residueMatrices F V H)

def residueRowData (p m x j : PTm n) :=
  weightedEntryData x (pairT (pairT p m) x) (frameTuple p m (unit p m)) j

ipra_subst residueRowData [subst_weightedEntryData,subst_pairT,subst_frameTuple,subst_unit]

#print axioms residueRow_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
