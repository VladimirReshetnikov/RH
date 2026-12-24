import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedOutputActive
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedOutputClass
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedOutputLabel

/-! # Embedding fixed classes with labels into tags and contracted classes -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B r k i i' a b h m : PTm 1} {T : PTm 2} {W : PTm 3}

theorem CyclicInclusion.fixed_embedding (c : CyclicInclusion M x p q S P I n)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B r)
    (u : UnitChoices M x p.enlarged (transportMatrix p p S) n h m T W)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x) :
    FixedClassEmbedding M x p.enlarged q.enlarged (cyclicClassAction p S k) h m
      (fixedUnitTag p.enlarged (transportMatrix p p S) n T) (matchedOutput p q S n I k T W) := by
  refine ⟨?_,fun hi fi ha => c.output_active pres f u hi fi ha,?_⟩
  · intro i hi fi
    have maximal := OrderProgram.enlarged_maximal (p := p) c.cyclic.generator.source
    exact c.cyclic.descent.periodic.fixed_tag_bound pres hi fi maximal u.bound
  · intro i i' a b hi fi hi' fi' ha hb same eq
    have first := c.output_class pres f u hi fi hi' fi' ha hb same eq
    refine ⟨first,c.output_label pres f u orig hi fi ha hb ?_⟩
    ipra_derive [eq,first]
    exact eq.eqTrans (congrInst3 (matchedOutput p q S n I k T W) first (.eqRefl b) (.eqRefl (var 0))).eqSymm

#print axioms CyclicInclusion.fixed_embedding

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
