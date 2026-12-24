import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedUnitRatio

/-! # The change of a representative as a quotient of units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L i j v w u : PTm 1}
variable {π Z : PTm 2}

/-- The ratio is a unit and multiplying it by the denominator gives the numerator. -/
theorem UnitColumn.ratio (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    UnitColumn M x p (unitRatio p v w) ∧
      matEq (algMul p.E p.d (unitRatio p v w) v) w p.d one ∈ theory M x := by
  refine ⟨b.mul (a.inverse ord).1 ord,?_⟩
  ipra_derive [ord,iv := a.integral,nv := a.unit]
  have inv := inverse_of_norm ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iv nv
  exact associate_cancel ord.andE₁.andE₁.andE₁ w (inverse_symm ord.andE₁.andE₁ inv)

theorem UnitLabels.change_at (d : UnitLabels M x p L π Z)
    (t : PeriodicAction M x p S n) (hi : lt i L ∈ theory M x) :
    lt (read (unitChange p S π Z) i) L ∈ theory M x ∧
      ((unitTable p L π Z).mul (read (unitChange p S π Z) i) i ≐
        read (unitAction p S π Z) i) ∈ theory M x := by
  obtain ⟨a,e⟩ := d.lift hi
  have b := a.action t
  obtain ⟨r,h⟩ := a.ratio b t.source
  rw [unitChange_at,unitAction_at]
  refine ⟨d.into r,?_⟩
  ipra_derive [m := d.map r a,eq := d.congr (r.mul a t.source) b h,e]
  exact ipra_chain [congrInst3 (unitTable p L π Z).op (.eqRefl _) e.eqSymm (.eqRefl (var 0)),
    ← m,eq]

#print axioms UnitColumn.ratio
#print axioms UnitLabels.change_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
