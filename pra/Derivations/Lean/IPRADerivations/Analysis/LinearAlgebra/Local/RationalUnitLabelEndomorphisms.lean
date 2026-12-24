import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelMap
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStableOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductScale

/-! # The action and orbit norm induced on unit labels -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read Hom)
open RationalCyclicProduct (respects_at orbitProduct orbitProduct_mul)
open RationalMatrixAlgebra (matMul matEq_symm)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L i j v w u : PTm 1}
variable {π Z A : PTm 2}

theorem UnitLabels.action (d : UnitLabels M x p L π Z) (t : PeriodicAction M x p S n)
    (s : StableLabels M x p S π) :
    Hom M x (unitTable p L π Z) (unitAction p S π Z) ∧
      ∀ {v}, UnitColumn M x p v →
        (read (unitAction p S π Z) (read π v) ≐ read π (matMul S v p.d p.d one)) ∈
          theory M x := by
  refine d.induced t.source (fun v => matMul S v p.d p.d one) (unitAction_at p S π Z)
    (fun a => a.action t) s ?_
  intro v w
  ipra_derive [ord := t.source,act := t.action]
  exact respects_at ord.andE₁.andE₁ act v w

theorem UnitLabels.norm (d : UnitLabels M x p L π Z) (t : PeriodicAction M x p S n)
    (s : StableLabels M x p S π) :
    Hom M x (unitTable p L π Z) (unitNorm p S n π Z) ∧
      ∀ {v}, UnitColumn M x p v →
        (read (unitNorm p S n π Z) (read π v) ≐ read π (orbitProduct p.E p.e S p.d v n)) ∈
          theory M x := by
  refine d.induced t.source (fun v => orbitProduct p.E p.e S p.d v n) (unitNorm_at p S n π Z)
    (fun a => a.prefix t n) (fun a b e => d.stable_orbit t s a b e n) ?_
  intro v w
  ipra_derive [ord := t.source,act := t.action]
  exact matEq_symm (orbitProduct_mul n v w ord.andE₁.andE₁ act)

#print axioms UnitLabels.action
#print axioms UnitLabels.norm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
