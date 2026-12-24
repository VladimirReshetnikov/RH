import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInvariantClassGrid
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassIndexFormula

/-! # Bound the image of an invariant class homomorphism by the fixed classes -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {σ G : PTm 2}
variable {k r a b i j u v : PTm 1}

theorem ClassHom.invariant_bound (g : ClassHom M x p q k r G) (s : ClassHom M x p p k k σ)
    (inv : ∀ {a}, p.Active M x a → (inst2 G (inst2 σ a (var 0)) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x) :
    le (p.values G).card (p.fixedCount σ) ∈ theory M x := by
  ipra_derive [ord := s.source,low := g.invariant_grid s inv,high := s.fixed_bound]
  have pos := ClassImage.card_pos (b := p.values (p.difference k σ)) ord
  exact Common.mul_cancel_le pos (le_congr (mul_comm _ _) (.eqRefl _) (le_trans low high))

theorem ClassHom.fixed_index_bound (g : ClassHom M x p q k r G) (s : ClassHom M x p p k k σ)
    (inv : ∀ {a}, p.Active M x a → (inst2 G (inst2 σ a (var 0)) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x) :
    le q.classNumber ((orbitQuotient p q G r).card * p.fixedCount σ) ∈ theory M x := by
  ipra_derive [eq := g.index_formula,bound := g.invariant_bound s inv]
  exact le_congr eq (.eqRefl _) (Common.mul_le_mul (le_refl _) bound)

#print axioms ClassHom.invariant_bound
#print axioms ClassHom.fixed_index_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
