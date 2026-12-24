import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPartialReindex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroPadding
import IPRADerivations.Core.Descent

/-! # Pulling a rational list back along a partial bijection

A missing forward image contributes zero by construction. Only the
original list needs a support test, at positions with no preimage. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPartialReindex

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open RationalArgmin (rationalEq)
open RationalArithmetic (select_one select_zero)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalSumPadding (keepPath subst_keepPath)

def pull (p g : PTm 2) (N : PTm 1) : PTm 2 :=
  keepPath p (inst1 N (var 1)) (inst2 g p (var 1))

theorem pull_at (p g : PTm 2) (N i : PTm 1) :
    inst2 (pull p g N) i (var 0) =
      keepPath (inst2 p i (var 0)) N (inst2 g (inst2 p i (var 0)) (var 0)) := by
  unfold pull
  rw [inst2]
  simp only [subst_keepPath,subst_inst1,subst_inst2,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var]
  rfl

variable {M : PRAModel} {x : M.V} {p q g : PTm 2} {K N i : PTm 1}

theorem pull_inside (g : PTm 2) (hi : lt (inst2 p i (var 0)) N ∈ theory M x) :
    (inst2 (pull p g N) i (var 0) ≐ inst2 g (inst2 p i (var 0)) (var 0)) ∈ theory M x := by
  rw [pull_at]
  ipra_derive [hi]
  exact select_one _ _ _ (sg_lt hi)

theorem pull_outside (g : PTm 2) (hi : le N (inst2 p i (var 0)) ∈ theory M x) :
    (inst2 (pull p g N) i (var 0) ≐ scalarZero) ∈ theory M x := by
  rw [pull_at]
  ipra_derive [hi]
  exact select_zero _ _ _ (sg_le hi)

theorem matching.sum_pull (h : matching M x p q K N (var 0))
    (support : ∀ j, lt j N ∈ theory M x → le K (inst2 q j (var 0)) ∈ theory M x →
      rationalEq (inst2 g j (var 0)) scalarZero ∈ theory M x) :
    (sum (pull p g N) K (var 0) ≐ sum g N (var 0)) ∈ theory M x := by
  refine sum_eq h ⟨fun _ _ hi => ?_,fun j hj => ⟨fun hi => ?_,support j hj⟩⟩
  · exact ipra_fact [e := pull_outside g hi] => rationalEq_of_eq e
  · have hit := (h _ j hi hj).mpr (by ipra_derive []; exact .eqRefl _)
    have inside := ipra_fact [hit,hj] => lt_congr hit.eqSymm (.eqRefl _) hj
    ipra_derive [hit,e := pull_inside g inside]
    exact rationalEq_of_eq (e.eqTrans (congrInst2 g hit (.eqRefl _)))

#print axioms pull_at
#print axioms pull_inside
#print axioms pull_outside
#print axioms matching.sum_pull

end LeanProofs.IPRA.Analysis.RationalPartialReindex
