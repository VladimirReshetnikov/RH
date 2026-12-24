import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalAffineIteration
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Iterating an affine bound from pointwise estimates

Bounded search turns estimates at all named indices into the universal
premise of the internal induction, including at nonstandard lengths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineEstimate

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalFiniteProduct (product)
open RationalFiniteSum (sum)

variable {D : PRAModel} {x : D.V} {N y : PTm 1} {H C A E : PTm 2}
  (steps : ∀ i, lt i N ∈ theory D x → step (inst2 H i y) (inst2 H (succ i) y)
    (inst2 C i y) (inst2 A i y) (inst2 E i y) ∈ theory D x)

include steps

theorem rows_of_steps : rows H C A E N y ∈ theory D x := by
  unfold rows
  rw [bounded_iff D x]
  · simpa only [subst_step,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      ConciseIPRA.PTm.subst_succ] using steps
  · exact ⟨trivial,trivial,trivial,trivial,trivial⟩

theorem bound_of_steps :
    rationalLE (inst2 H N y) (add (multiply (product C N y) (inst2 H zero y))
      (multiply (product A N y) (sum E N y))) ∈ theory D x :=
  ipra_fact [h := rows_of_steps steps] => bound H C A E N y h

#print axioms rows_of_steps
#print axioms bound_of_steps

end LeanProofs.IPRA.Analysis.RationalAffineEstimate
