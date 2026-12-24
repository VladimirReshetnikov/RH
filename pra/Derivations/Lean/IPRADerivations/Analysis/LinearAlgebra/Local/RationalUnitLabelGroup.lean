import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabels
import IPRADerivations.Algebra.FiniteAlgebra.TranslationMonoid
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # A group structure on any finite multiplicative labelling of units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L i j v w u : PTm 1}
variable {π Z : PTm 2}

theorem UnitLabels.group (d : UnitLabels M x p L π Z)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) : (unitTable p L π Z).Group M x := by
  have oneU : UnitColumn M x p p.e := by
    refine ⟨ipra_fact [ord] => ord.andE₂.andE₂.andE₁,?_⟩
    ipra_derive [ord]
    exact norm_unit ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁
  have refl (v : PTm 1) : (read π v ≐ read π v) ∈ theory M x := by
    ipra_derive []
    exact .eqRefl _
  refine TranslationTable.group_of_inverse (d.into oneU) ?_ ?_ ?_ ?_ ?_
  · intro i j hi hj
    rw [unitTable_at]
    exact d.into ((d.lift hi).1.mul (d.lift hj).1 ord)
  · intro i hi
    obtain ⟨a,e⟩ := d.lift hi
    have h := d.congr (oneU.mul a ord) a (by
      ipra_derive [ord]
      ipra_alg_expr ord.andE₁.andE₁)
    ipra_derive [m := d.map_at oneU a (refl _) e,h,e]
    exact ipra_chain [← m,h,e]
  · intro i j k hi hj hk
    obtain ⟨a,e⟩ := d.lift hi
    obtain ⟨b,f⟩ := d.lift hj
    obtain ⟨c,g⟩ := d.lift hk
    have ab := a.mul b ord
    have bc := b.mul c ord
    have h := d.congr (ab.mul c ord) (a.mul bc ord) (by
      ipra_derive [ord]
      ipra_alg_expr ord.andE₁.andE₁)
    ipra_derive [l := d.map_at ab c (d.map_at a b e f) g,h,
      r := d.map_at a bc e (d.map_at b c f g)]
    exact ipra_chain [← l,h,r]
  · intro i j hi hj
    rw [unitTable_at,unitTable_at]
    have a := (d.lift hi).1
    have b := (d.lift hj).1
    apply d.congr (a.mul b ord) (b.mul a ord)
    ipra_derive [ord]
    ipra_alg_expr ord.andE₁.andE₁
  · intro i hi
    obtain ⟨a,e⟩ := d.lift hi
    obtain ⟨b,h⟩ := a.inverse ord
    refine ⟨_,d.into b,?_⟩
    ipra_derive [m := d.map_at a b e (refl _),u := d.congr (a.mul b ord) oneU h]
    exact m.eqSymm.eqTrans u

#print axioms UnitLabels.group

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
