import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Entries of finite weighted matrix sums

A scalar reader can compute an entry by matching each weighted
coefficient as a rational value. The resulting sum has the same
code as the matrix entry. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum sum_ext termwiseEq subst_term)
open RationalGreedySubspaceSelection (matSum_at)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalMatrixAlgebra (cell_congr)
open RationalMatrixScaling (scaleMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c F H : PTm 2} {N w x y m i j : PTm n}

def weightedEntryMatch (c F H : PTm 2) (N w x y i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (multiply (inst2 c (var 0) (Syn.shift w))
      (cell (inst2 F (var 0) (Syn.shift x)) (Syn.shift i) (Syn.shift j)))
      (inst2 H (var 0) (Syn.shift y)))

ipra_subst weightedEntryMatch [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_multiply,
  subst_cell,subst_inst2]

theorem weighted_entry_of_match (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] weightedEntryMatch c F H N w x y i j) :
    Γ ⊢[PRAAx] cell (weighted c F N w x m) i j ≐ sum H N y := by
  unfold weighted
  refine (matSum_at _ _ _ _ _ _ hi hj).eqTrans ?_
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hk] with [hi,hj] using [subst_term,subst_rationalEq,subst_pairT,subst_data]
  refine rationalEq_trans (rationalEq_of_eq (matSumCellBody_at _ _ _ _ _)) ?_
  refine rationalEq_trans (rationalEq_of_eq
    (cell_congr (weighted_at c F _ _ _ _) (.eqRefl _) (.eqRefl _))) ?_
  exact rationalEq_trans (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hi hj)) (h.allOpen.wk.impE hk)

def weightedEntryData (w x i j : PTm n) := pairT (pairT w x) (pairT i j)

ipra_subst weightedEntryData

def weightedEntryBody (c F : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  multiply (inst2 c (var 0) (fstT a)) (cell (inst2 F (var 0) (sndT a)) (fstT b) (sndT b))

theorem weightedEntry_at (c F : PTm 2) (w x i j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedEntryBody c F) k (weightedEntryData w x i j) ≐
      multiply (inst2 c k w) (cell (inst2 F k x) i j) := by
  ipra_eval! [weightedEntryBody,weightedEntryData,subst_multiply,subst_cell,subst_inst2]

theorem weighted_entry (c F : PTm 2) (N w x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (weighted c F N w x m) i j ≐
      sum (weightedEntryBody c F) N (weightedEntryData w x i j) := by
  apply weighted_entry_of_match hi hj
  unfold weightedEntryMatch
  ipra_enter [_hk] using [subst_rationalEq,subst_multiply,subst_inst2,subst_cell,subst_weightedEntryData]
  exact rationalEq_of_eq (weightedEntry_at c F _ _ _ _ _).eqSymm

#print axioms weighted_entry_of_match
#print axioms weightedEntry_at
#print axioms weighted_entry

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
