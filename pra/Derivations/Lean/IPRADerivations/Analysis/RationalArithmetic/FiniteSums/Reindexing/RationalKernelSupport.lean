import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelModels
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms

/-! A nonzero weighted sum names a column whose weight and value are both nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalKernel

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (counterexample_iff)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalFiniteFubini (column columnFirst column_sum_at columnSumBody)

variable {M : PRAModel} {x : M.V}

theorem moment_product_cases (q c : PTm 1) :
    (multiply q c ≐ scalarZero) ∈ theory M x ∨
      neg (q ≐ scalarZero) ∈ theory M x ∧ neg (c ≐ scalarZero) ∈ theory M x := by
  have split (u : PTm 1) : (u ≐ scalarZero) ∈ theory M x ∨ neg (u ≐ scalarZero) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (eq_or_ne u scalarZero)
  rcases split q with hq|hq
  · exact .inl (of_derivation (ipra_uses [hq])
      ((RationalAlgebra.multiply_congr Prf.hyp0 (.eqRefl c)).eqTrans (RationalDivision.multiply_zero_left _)))
  rcases split c with hc|hc
  · exact .inl (of_derivation (ipra_uses [hc])
      ((RationalAlgebra.multiply_congr (.eqRefl q) Prf.hyp0).eqTrans (RationalDivision.multiply_zero_right _)))
  exact .inr ⟨hq,hc⟩

theorem weighted_column_support (W Q : PTm 2) (A : PTm 3) (r m t : PTm 1) {z : PTm 1}
    (eq : (z ≐ columnFirst (tensor W Q A) r m t) ∈ theory M x)
    (nz : neg (z ≐ scalarZero) ∈ theory M x) :
    ∃ l : PTm 1, lt l m ∈ theory M x ∧ neg (inst2 Q l t ≐ scalarZero) ∈ theory M x ∧
      neg (column (first W A) l r t ≐ scalarZero) ∈ theory M x := by
  let K := tensor W Q A
  obtain ⟨l,hl,off⟩ := (counterexample_iff M x
    (inst2 (columnSumBody K) (var 0) (Syn.shift (pairT r t)) ≐ scalarZero) trivial m).mp
      fun h => nz (of_derivation (ipra_uses [eq, h]) (Prf.hyp0.eqTrans
        (RationalSumZero.sum_of_zero (columnSumBody K) m (pairT r t) Prf.hyp1)))
  simp only [Fm.subst_eq, subst_inst2, subst_scalarZero, Syn.subst_inst_shift,
    Syn.subst_var, Syn.inst_zero] at off
  rcases moment_product_cases (M := M) (x := x) (inst2 Q l t) (column (first W A) l r t)
    with zero|live
  · exact (off (of_derivation (ipra_uses [zero]) ((column_sum_at K l r t).eqTrans
      ((column_value W Q A l r t).eqTrans Prf.hyp0)))).elim
  exact ⟨l,hl,live⟩

#print axioms moment_product_cases
#print axioms weighted_column_support

end LeanProofs.IPRA.Analysis.RationalKernel
