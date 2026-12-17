import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixWeights

/-! # Scalar criteria for redistributing matrix contributions

Weights with equal sums in each column give the same column totals.
For a partition of unity, the column totals recover the source list. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W V : PTm 2} {J I K z y : PTm n}

def weightBalance (W V : PTm 2) (I K J z y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    rationalEq (sum W (Syn.shift I) (pairT (var 0) (Syn.shift z)))
      (sum V (Syn.shift K) (pairT (var 0) (Syn.shift y))))

def unitWeights (W : PTm 2) (I J z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    rationalEq (sum W (Syn.shift I) (pairT (var 0) (Syn.shift z))) scalarOne)

ipra_subst weightBalance [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_sum]
ipra_subst unitWeights [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_sum,subst_scalarOne]

theorem columns_of_balance (F : PTm 2) (s x : PTm n)
    (balance : Γ ⊢[PRAAx] weightBalance W V I K J z y) :
    Γ ⊢[PRAAx] agrees (columnTotals (distributed W F)) (columnTotals (distributed V F)) J
      (totalsData I s (weightsData s z x)) (totalsData K s (weightsData s y x)) s := by
  have weights := balance.allOpen
  unfold agrees
  ipra_enter [hj] using [subst_inst2,subst_matEq,subst_totalsData,subst_weightsData]
  exact matEq_trans (distributed_column W F _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (weights.wk.impE hj) (matEq_refl _ _ _))
    (matEq_symm (distributed_column V F _ _ _ _ _)))

theorem columns_of_unity (F : PTm 2) (s x : PTm n) (unit : Γ ⊢[PRAAx] unitWeights W I J z) :
    Γ ⊢[PRAAx] agrees F (columnTotals (distributed W F)) J
      x (totalsData I s (weightsData s z x)) s := by
  have weights := unit.allOpen
  unfold agrees
  ipra_enter [hj] using [subst_inst2,subst_matEq,subst_totalsData,subst_weightsData]
  exact matEq_symm (matEq_trans (distributed_column W F _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (weights.wk.impE hj) (matEq_refl _ _ _))
      (scaleMat_one _ _ _)))

#print axioms columns_of_balance
#print axioms columns_of_unity

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
