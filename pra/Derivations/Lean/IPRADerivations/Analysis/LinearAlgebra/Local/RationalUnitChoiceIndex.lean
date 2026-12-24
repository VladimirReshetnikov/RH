import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedIdentityUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedClassEmbedding

/-! # The cyclic norm index bound from an inequality for fixed units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B r k s i i' a b h m : PTm 1} {T : PTm 2} {W : PTm 3}

theorem CyclicInclusion.index_of_choices (c : CyclicInclusion M x p q S P I n)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B r)
    (u : UnitChoices M x p.enlarged (transportMatrix p p S) n h m T W)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (low : ClassPresentations M x q.enlarged.E q.enlarged.e q.d q.enlarged.D s)
    (ratio : le (n * h) m ∈ theory M x) :
    le n (cyclicQuotient p q S P n k s).card ∈ theory M x :=
  c.cyclic.index_bound pres low (c.cyclic.descent.periodic.tag_positive u) ratio
    (c.fixed_embedding pres f u orig)

#print axioms CyclicInclusion.index_of_choices

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
