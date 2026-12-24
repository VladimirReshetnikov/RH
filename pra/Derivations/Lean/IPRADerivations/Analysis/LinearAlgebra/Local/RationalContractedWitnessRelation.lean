import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIncludedFixed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWitnessRelation

/-! # Equality of contracted classes yields a unit coboundary -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul matMul_replace_left)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {S P I n A B m R C D w w' γ γ' : PTm 1}

theorem CyclicInclusion.contracted_relation (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B m)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (a : fullIdeal p.enlarged.E R p.d ∈ theory M x)
    (h : AdjustedWitness M x p.enlarged (transportMatrix p p S) C D w γ)
    (h' : AdjustedWitness M x p.enlarged (transportMatrix p p S) C D w' γ')
    (stable : MapsIdeal M x (multiplied p.enlarged.E R p.d γ)
      (multiplied p.enlarged.E R p.d γ) p.d (transportMatrix p p S))
    (stable' : MapsIdeal M x (multiplied p.enlarged.E R p.d γ')
      (multiplied p.enlarged.E R p.d γ') p.d (transportMatrix p p S))
    (eq : (classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D
        (contractedIdeal p q I (multiplied p.enlarged.E R p.d γ)) ≐
      classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D
        (contractedIdeal p q I (multiplied p.enlarged.E R p.d γ'))) ∈ theory M x) :
    ∃ v, integerRect v p.d one ∈ theory M x ∧ (norm p.enlarged.E p.d v ≐ one) ∈ theory M x ∧
      matEq (algMul p.enlarged.E p.d w' (matMul (transportMatrix p p S) v p.d p.d one))
        (algMul p.enlarged.E p.d w v) p.d one ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  have ord := t.source
  have l := ipra_fact [ord,a,ig := h.integral,lg := h.live] => multiplied_full ord a ig lg
  have l' := ipra_fact [ord,a,ig := h'.integral,lg := h'.live] => multiplied_full ord a ig lg
  have g := member_homothety c.cyclic.relativeNorm.target (c.contracted l') (c.contracted l)
    (ipra_fact [eq] => eq.eqSymm)
  have lift := c.lift_homothety f l' l stable' stable g
  have maximal := OrderProgram.enlarged_maximal (p := p) c.cyclic.generator.source
  refine h.relation h' t maximal a lift ?_
  ipra_derive [fixed := c.included_fixed orig]
  exact matMul_replace_left _ one fixed

#print axioms CyclicInclusion.contracted_relation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
