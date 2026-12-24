import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Bounding a nonnegative rational sum by a majorant at a model point -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalNonnegativeFiniteSums (sum_nonnegative)

theorem sum_interval {M : PRAModel} {x : M.V} {f w : PTm 2} {N y e : PTm 1}
    (mass : rationalLE (sum w N y) e ∈ theory M x)
    (rows : ∀ i, lt i N ∈ theory M x →
      (rationalLE scalarZero (inst2 f i y) ⋏ rationalLE (inst2 f i y) (inst2 w i y)) ∈ theory M x) :
    (rationalLE scalarZero (sum f N y) ⋏ rationalLE (sum f N y) e) ∈ theory M x := by
  have bounds : Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE scalarZero (inst2 f (var 0) (Syn.shift y)) ⋏
      rationalLE (inst2 f (var 0) (Syn.shift y)) (inst2 w (var 0) (Syn.shift y))) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ N).mpr ?_
    · exact ⟨le_QF _ _,le_QF _ _⟩
    simp only [Fm.subst_and,subst_rationalLE,subst_scalarZero,subst_inst2,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact rows
  exact ipra_fact [bounds,mass] => Prf.andI
    (sum_nonnegative f N y (.allImpI bounds.allImpOpen.andE₁))
    (transitive (sum_monotone f w N y y (.allImpI bounds.allImpOpen.andE₂)) mass)

#print axioms sum_interval

end LeanProofs.IPRA.Analysis.RationalFiniteSum
