import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSingleRaw
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # A single supported rational value at an arithmetic model point

An omitted entry may use any representation of zero. Recoding the
summands turns this value condition into literal support at one index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSumSingle

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_imp_iff mem_neg_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (recode recode_guard)
open RationalDivision (rationalEq_recode rationalEq_of_eq rationalEq_trans recode_eq_of_rationalEq)
open RationalFiniteSum (sum sum_ext)
open RationalGaussianEmbedding (scalarZero subst_scalarZero scalar_recode_zero)
open private inst_recode from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSingleRaw

theorem single_value {M : PRAModel} {x : M.V} {N k y : PTm 1} {F : PTm 2}
    (hk : lt k N ∈ theory M x)
    (off : ∀ i, lt i N ∈ theory M x → (i ≐ k) ∉ theory M x →
      rationalEq (inst2 F i y) scalarZero ∈ theory M x) :
    rationalEq (sum F N y) (inst2 F k y) ∈ theory M x := by
  have support : supportedAt (recode F) N k y ∈ theory M x := by
    rw [supportedAt,bounded_iff M x]
    case q => exact ⟨⟨trivial,trivial⟩,trivial⟩
    intro i hi
    simp only [neg,Fm.subst_imp,Fm.subst_bot,Fm.subst_eq,subst_inst2,subst_scalarZero,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    rw [inst_recode]
    apply mem_imp_iff.mpr
    intro ne
    exact ipra_fact [h := off i hi (mem_neg_iff.mp ne)] =>
      (recode_eq_of_rationalEq h).eqTrans scalar_recode_zero
  ipra_derive [hk,support]
  have hit := sum_single (recode F) N k y hk support (by rw [inst_recode]; exact recode_guard _)
  rw [inst_recode] at hit
  refine rationalEq_trans (rationalEq_of_eq (Prf.eqTrans ?_ hit)) (rationalEq_recode _)
  apply Prf.eqSymm
  apply sum_ext
  unfold RationalFiniteSum.termwiseEq RationalFiniteSum.term
  ipra_enter [_hi] using [subst_rationalEq,subst_inst2]
  rw [inst_recode]
  exact rationalEq_recode _

#print axioms single_value

end LeanProofs.IPRA.Analysis.RationalSumSingle
