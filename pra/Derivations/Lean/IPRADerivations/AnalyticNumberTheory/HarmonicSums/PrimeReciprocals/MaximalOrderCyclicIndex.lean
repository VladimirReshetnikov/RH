import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoiceIndex
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderPresentations

/-! # Cyclic norm index for the two computed maximal orders -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B r k i i' a b h m : PTm 1} {T : PTm 2} {W : PTm 3}

/-- The norm quotient for the computed maximal orders, using their
canonical class denominators for both class computations. -/
def maximalCyclicQuotient (p q : OrderProgram) (S P n : PTm 1) :=
  cyclicQuotient p q S P n (classDenominator p.d p.enlarged.D) (classDenominator q.d q.enlarged.D)

theorem CyclicInclusion.maximal_index (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B r)
    (u : UnitChoices M x p.enlarged (transportMatrix p p S) n h m T W)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (ratio : le (n * h) m ∈ theory M x) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x :=
  c.index_of_choices (OrderProgram.enlarged_presentations (p := p) c.cyclic.generator.source)
    f u orig (OrderProgram.enlarged_presentations (p := q) c.inclusion.source) ratio

#print axioms CyclicInclusion.maximal_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
