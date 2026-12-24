import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCorrectedKernelRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectedRelation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNormDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitQuotient

/-! # Build the finite quotient witnesses from a norm lift in the kernel -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n B η θ v w u i j : PTm 1}
variable {R : TranslationTable} {F G H J π U V Z K : PTm 2}

theorem UnitProjection.quotient (d : UnitProjection M x p S n R F G π Z) (t : PeriodicAction M x p S n)
    (k : KernelNormLift M x p S n R π K)
    (s : TranslationTable.Subgroup M x R H B)
    (h : NormDescent M x p S R F H π B) :
    UnitQuotient M x p S n R F G H π (correctedPair p S n R F π Z K)
      (correctedRow p S n K Z) B := by
  refine ⟨d.group,d.product,d.difference,fun hi => d.zero t hi,s,fun a => d.fixed t a,
    fun a b e => d.correct_pair t k h a b e,?_,?_⟩
  · intro i hi e
    exact (d.correct_row t k hi e).2.2
  intro i j hi hj e f rel
  obtain ⟨a,u,_⟩ := d.correct_row t k hi e
  obtain ⟨b,v,_⟩ := d.correct_row t k hj f
  exact d.relation t a b u v rel

#print axioms UnitProjection.quotient

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
