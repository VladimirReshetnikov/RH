import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalMaskDifference
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Recognizing a rational identity matrix from its entries -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_pair_iff)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (scalarOne)

variable {M : PRAModel} {x : M.V}

theorem matEq_of_cells {A B r s : PTm 1}
    (cells : ∀ i j, lt i r ∈ theory M x → lt j s ∈ theory M x →
      rationalEq (cell A i j) (cell B i j) ∈ theory M x) :
    matEq A B r s ∈ theory M x := by
  rw [matEq, matEqRow, bounded_pair_iff M x]
  case q => exact trivial
  simpa only [subst_rationalEq, subst_cell, Syn.subst_var, Syn.up_zero, Syn.inst_zero,
    Syn.subst_up_shift, Syn.subst_inst_shift] using cells

theorem identity_of_cells {S r : PTm 1}
    (h : ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
      RationalMask.pick M x ((i ≐ j) ∈ theory M x) (cell S i j) scalarOne) :
    matEq S (identityMat r) r r ∈ theory M x := by
  apply matEq_of_cells
  intro i j hi hj
  by_cases e : (i ≐ j) ∈ theory M x
  · ipra_derive [hi, hj, e, hit := (h i j hi hj).1 e]
    exact rationalEq_of_lookups (.eqRefl _) (identityMat_diag r i j hi hj e) hit
  · ipra_derive [hi, hj, ne := mem_neg_iff.mpr e, miss := (h i j hi hj).2 e]
    exact rationalEq_of_lookups (.eqRefl _) (identityMat_off r i j hi hj ne) miss

#print axioms matEq_of_cells
#print axioms identity_of_cells

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
