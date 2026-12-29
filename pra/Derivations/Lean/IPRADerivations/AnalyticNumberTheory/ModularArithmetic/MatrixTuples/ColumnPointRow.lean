import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResiduePointSum

/-! # The row defined by a finite sum of residue traces

Take the identity row of the weighted matrix sum. This gives a
single comparison row whose entries are the prescribed point sums,
even when they only approximate the target. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (unit subst_unit basisChange_unit)
open GaussianPolynomialDeterminantTerms (cell)
open RationalInnerInverse (inRows nextRow_entry inRows_nextRow)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAverages (weighted subst_weighted weighted_entry)
open RationalPowerFit (weighted_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2} {p m N x j : PTm n}

def pointRow (F V H : PTm 2) (p m N x : PTm n) :=
  let M := Tuple.total p m one
  let A := weighted (residueScalar H) (residueMatrices F V H) N x (pairT (pairT p m) x) M
  nextRow A (frameTuple p m (unit p m)) M

ipra_subst pointRow [subst_nextRow,subst_weighted,subst_pairT,subst_frameTuple,subst_unit,Tuple.subst_total]

theorem pointRow_at (F V H : PTm 2) (N x : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] cell (pointRow F V H p m N x) zero j ≐ pointSum F V H p m (tupleDual p m j) N x := by
  have hi := (basisTuple_read hf (basisChange_unit m hf.andE₁)).andE₁.andE₁
  exact ipra_chain [nextRow_entry _ _ hj,weighted_entry _ _ _ _ _ hi hj,residueRow_sum F V H N x hf hj]

theorem pointRow_rows (hf : Γ ⊢[PRAAx] field p m) (v : Γ ⊢[PRAAx] residueList F V H p m N x) :
    let M := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) (pointRow F V H p m N x) M M one :=
  inRows_nextRow (basisTuple_read hf (basisChange_unit m hf.andE₁)).andE₁.andE₁
    (weighted_rows (residueScalar H) x (residueList_rows hf v))

#print axioms pointRow_at
#print axioms pointRow_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
