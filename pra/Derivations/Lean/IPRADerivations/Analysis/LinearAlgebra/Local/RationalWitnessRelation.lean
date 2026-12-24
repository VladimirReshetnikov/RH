import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedCoboundary
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMultiplierUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalHomothety

/-! # A fixed homothety relates the two witness factors by a unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S C D w w' γ γ' n R f s : PTm 1}

theorem AdjustedWitness.relation (h : AdjustedWitness M x p S C D w γ)
    (h' : AdjustedWitness M x p S C D w' γ') (t : PeriodicAction M x p S n)
    (maximal : p.Maximal M x) (a : fullIdeal p.E R p.d ∈ theory M x)
    (g : MemberHomothety M x p.E p.d (multiplied p.E R p.d γ') (multiplied p.E R p.d γ) f s)
    (fix : matEq (matMul S f p.d p.d one) f p.d one ∈ theory M x) :
    ∃ v, integerRect v p.d one ∈ theory M x ∧ (norm p.E p.d v ≐ one) ∈ theory M x ∧
      matEq (algMul p.E p.d w' (matMul S v p.d p.d one)) (algMul p.E p.d w v)
        p.d one ∈ theory M x := by
  have ord := t.source
  obtain ⟨inc,rev⟩ := g.containments ord a h.integral h.live h'.integral h'.live
  have it := ipra_fact [ord,if' := g.integral,ig := h.integral] => integer_product ord.andE₂.andE₁ if' ig
  have lt := ipra_fact [ord,lf := g.live,lg := h.live] => product_live ord.andE₁ lf lg
  have ih := ipra_fact [ig := h'.integral] => integer_scale s ig
  have lh := ipra_fact [ord,hs := g.positive,lg := h'.live] => scaled_live ord.andE₁.andE₁ hs lg
  obtain ⟨v,iv,unit,eq⟩ := maximal.multiplier_unit a it lt ih lh inc rev
  exact ⟨v,iv,unit,h.coboundary h' t fix g.positive eq⟩

#print axioms AdjustedWitness.relation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
