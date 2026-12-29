import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndividualRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerFitKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedEntry

/-! # A weighted sum of a fixed row in a family of matrices

A scalar identity at each column identifies the given row with
one row of the weighted matrix sum. Thus the common row space
contains it even for an empty family. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum subst_sum)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalDefect (matEq_subMat)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted subst_weighted weightedEntryBody weightedEntryData
  subst_weightedEntryData weighted_entry)
open RationalMatrixValuation (nextRow_mul)
open RationalPowerFit (weighted_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c F : PTm 2} {A B D b m r N w x i j : PTm n}

theorem inRows_nextRow (hi : Γ ⊢[PRAAx] lt i r) (h : Γ ⊢[PRAAx] inRows B A b m r) :
    Γ ⊢[PRAAx] inRows B (nextRow A i m) b m one := by
  have row := le_congr (succ_eq_add_one i) (.eqRefl r) hi
  have cols := le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl (Γ := Γ) m)
  exact rows_of_factor (matEq_trans (matEq_subMat row cols h)
    (matEq_symm (nextRow_mul (correction A B r b m) B b m hi)))

def singleRowSum (c F : PTm 2) (N w x i D m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rationalEq (cell (Syn.shift D) zero (var 0))
      (sum (weightedEntryBody c F) (Syn.shift N)
        (weightedEntryData (Syn.shift w) (Syn.shift x) (Syn.shift i) (var 0))))

ipra_subst singleRowSum [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell,subst_sum,
  subst_weightedEntryData]

theorem singleRowSum_at (e : Γ ⊢[PRAAx] singleRowSum c F N w x i D m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell D zero j)
      (sum (weightedEntryBody c F) N (weightedEntryData w x i j)) := by
  ipra_elim e at j with [hj] using [singleRowSum,subst_rationalEq,subst_cell,subst_sum,subst_weightedEntryData]

theorem singleRowSum_matEq (hi : Γ ⊢[PRAAx] lt i m)
    (e : Γ ⊢[PRAAx] singleRowSum c F N w x i D m) :
    Γ ⊢[PRAAx] matEq D (nextRow (weighted c F N w x m) i m) one m := by
  unfold matEq matEqRow
  ipra_enter [hr,hj] with [hi,e] using [subst_singleRowSum,subst_cell,subst_rationalEq,
    subst_nextRow,subst_weighted]
  ipra_rw [Order.eq_zero_of_lt_one hr] using [subst_rationalEq,subst_cell]
  exact rationalEq_trans (singleRowSum_at e hj) (rationalEq_of_eq
    ((nextRow_entry _ _ hj).eqTrans (weighted_entry c F _ _ _ hi hj)).eqSymm)

theorem inRows_singleRowSum (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] eachInRows F N x B b m m)
    (e : Γ ⊢[PRAAx] singleRowSum c F N w x i D m) :
    Γ ⊢[PRAAx] inRows B D b m one :=
  inRows_of_matEq (singleRowSum_matEq hi e) (inRows_nextRow hi (weighted_rows c w h))

#print axioms inRows_nextRow
#print axioms singleRowSum_at
#print axioms singleRowSum_matEq
#print axioms inRows_singleRowSum

end LeanProofs.IPRA.Analysis.RationalInnerInverse
