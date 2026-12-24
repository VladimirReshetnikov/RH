import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelGroup
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelChange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelEndomorphisms
import IPRADerivations.Algebra.FiniteAlgebra.TranslationChange

/-! # Stable multiplicative labels give the unit projection -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalMatrixAlgebra (matMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L i j v w u : PTm 1}
variable {π Z : PTm 2}

theorem UnitLabels.projection (d : UnitLabels M x p L π Z) (t : PeriodicAction M x p S n)
    (s : StableLabels M x p S π) :
    UnitProjection M x p S n (unitTable p L π Z) (unitNorm p S n π Z)
      (unitChange p S π Z) π Z := by
  have l := d.group t.source
  obtain ⟨act,proj⟩ := d.action t s
  obtain ⟨prod,orb⟩ := d.norm t s
  have diff := l.change_hom (G := unitChange p S π Z) act
    (fun hi => (d.change_at t hi).1) (fun hi => (d.change_at t hi).2)
  refine ⟨l,prod,diff,d.into,d.congr,d.map,?_,orb,d.lift⟩
  intro v a
  exact ipra_fact [e := (d.change_at t (d.into a)).2,h := proj a] => e.eqTrans h

theorem UnitProjection.change_trivial {R : TranslationTable} {F G : PTm 2}
    (d : UnitProjection M x p S n R F G π Z) (a : UnitColumn M x p v)
    (fix : (read π (matMul S v p.d p.d one) ≐ read π v) ∈ theory M x) :
    (read G (read π v) ≐ R.e) ∈ theory M x := by
  exact d.group.change_fixed (d.into a) (d.difference.into (d.into a))
    (ipra_fact [e := d.change a,fix] => e.eqTrans fix)

#print axioms UnitLabels.projection
#print axioms UnitProjection.change_trivial

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
