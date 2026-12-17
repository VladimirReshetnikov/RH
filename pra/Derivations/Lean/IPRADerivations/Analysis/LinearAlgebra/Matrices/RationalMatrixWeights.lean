import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixRedistribution
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-! # Split each matrix in a list among rows by rational weights

The matrix for a column is fixed, while the weight can depend on
both indices. There is no sign restriction on the weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFubini (columnBody column_entry)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum subst_sum sum_ext termwiseEq subst_term)
open RationalGreedySubspaceSelection (matSum matSum_at subst_matSum)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalMatrixAlgebra
open RationalSumLinearity (scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s r c : PTm n}

def weightsData (s z x : PTm n) := pairT s (pairT z x)

ipra_subst weightsData

def distributed (W F : PTm 2) : PTm 3 :=
  let s := fstT (var 2)
  let zx := sndT (var 2)
  scaleMat (inst2 W (var 0) (pairT (var 1) (fstT zx))) (inst2 F (var 1) (sndT zx)) s s

theorem distributed_at (W F : PTm 2) (i j s z x : PTm n) :
    Γ ⊢[PRAAx] inst3 (distributed W F) i j (weightsData s z x) ≐
      scaleMat (inst2 W i (pairT j z)) (inst2 F j x) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,weightsData s z x] (distributed W F) ≐ _
  simp only [distributed,subst_scaleMat,subst_inst2,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [weightsData,subst_scaleMat,subst_inst2,subst_pairT]

private theorem column_cell (W F : PTm 2) (j I z x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r s) (hc : Γ ⊢[PRAAx] lt c s) :
    Γ ⊢[PRAAx] cell (matSum (columnBody (distributed W F)) I (pairT j (weightsData s z x)) s) r c ≐
      multiply (sum W I (pairT j z)) (cell (inst2 F j x) r c) := by
  refine (matSum_at _ _ _ _ _ _ hr hc).eqTrans ?_
  have e := (sum_homogeneous (Γ := Γ) W I (cell (inst2 F j x) r c) (pairT j z)).eqTrans
    (multiply_commutative _ _)
  refine Prf.eqTrans ?_ e
  apply sum_ext
  unfold termwiseEq
  ipra_enter [_hi] with [hr,hc] using [subst_rationalEq,subst_term,subst_cell,subst_weightsData]
  apply rationalEq_of_eq
  refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
  refine (cell_congr ((column_entry _ _ _ _).eqTrans (distributed_at W F _ _ _ _ _))
    (.eqRefl _) (.eqRefl _)).eqTrans ?_
  exact (scaleMat_at _ _ _ _ _ _ hr hc).eqTrans
    ((multiply_commutative _ _).eqTrans (scaled_term W _ _ _).eqSymm)

theorem distributed_column (W F : PTm 2) (j I s z x : PTm n) :
    Γ ⊢[PRAAx] matEq (inst2 (columnTotals (distributed W F)) j
      (totalsData I s (weightsData s z x))) (scaleMat (sum W I (pairT j z)) (inst2 F j x) s s) s s := by
  refine matEq_trans (matEq_of_eq (columnTotals_at _ _ _ _ _)) ?_
  unfold matEq matEqRow
  ipra_enter [hr,hc] using [subst_rationalEq,subst_cell,subst_matSum,subst_weightsData,
    subst_scaleMat,subst_sum,subst_inst2]
  exact rationalEq_of_eq ((column_cell W F _ _ _ _ hr hc).eqTrans
    (scaleMat_at _ _ _ _ _ _ hr hc).eqSymm)

#print axioms distributed_at
#print axioms distributed_column

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
