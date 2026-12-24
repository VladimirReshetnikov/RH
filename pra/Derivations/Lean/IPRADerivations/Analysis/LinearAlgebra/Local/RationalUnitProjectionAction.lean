import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedIdentityUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitProjection

/-! # The identity and fixed points of the projected unit action -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalMatrixAlgebra (matMul)
open RationalStarAlgebraTraceForm (algCoords_regRep)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n v : PTm 1}
variable {R : TranslationTable} {F G π Z : PTm 2}

theorem UnitProjection.identity (d : UnitProjection M x p S n R F G π Z)
    (t : PeriodicAction M x p S n) : (read π p.e ≐ R.e) ∈ theory M x := by
  have u := t.identity_fixed.column
  have i := d.into u
  have eq := d.congr (u.mul u t.source) u
    (ipra_fact [ord := t.source] => algCoords_regRep p.E p.e p.d p.e ord.andE₁.andE₁.andE₁)
  refine d.group.cancel_left i d.group.identity i ?_
  ipra_derive [m := d.map u u,eq,r := d.group.right i]
  exact m.eqSymm.eqTrans (eq.eqTrans r.eqSymm)

theorem UnitProjection.action_fixed (d : UnitProjection M x p S n R F G π Z)
    (a : UnitColumn M x p v) (h : (read G (read π v) ≐ R.e) ∈ theory M x) :
    (read π (matMul S v p.d p.d one) ≐ read π v) ∈ theory M x := by
  ipra_derive [m := d.change a,h,u := d.group.left (d.into a)]
  exact m.eqSymm.eqTrans ((congrInst3 R.op h (.eqRefl (read π v)) (.eqRefl (var 0))).eqTrans u)

#print axioms UnitProjection.identity
#print axioms UnitProjection.action_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
