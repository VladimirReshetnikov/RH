import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOperationClosure

/-! # Symmetry and translation on the closed tag image

Closure supplies witnesses. Commuting the inputs or moving one
witness then determines the label of the new result. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1}
  {P Q : PTm 3} {u w : PTm 1}

theorem Closed.symmetric (cl : b.Closed M x P Q) (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : b.TagLaws M x P Q) (ha : b.Live M x a) (hu : b.Live M x u) :
    (inst3 (b.operation P Q) u (b.label a) (var 0) ≐
      inst3 (b.operation P Q) a (b.label u) (var 0)) ∈ theory M x := by
  have hj := ipra_fact [ord,ha] => label_lt ord ha
  have hk := ipra_fact [ord,hu] => label_lt ord hu
  obtain ⟨da,ea⟩ := read_label ord hj
  obtain ⟨du,eu⟩ := read_label ord hk
  obtain ⟨hw,read⟩ := result_spec ord P Q u (b.label a)
  have left := h.replace hu da ha hw ea (cl hu hj)
  have right := h.replace ha hu du hw (ipra_fact [eu] => eu.eqSymm) (h.swap hu ha hw left)
  exact ipra_fact [read,eq := right.label ord hw] => read.eqSymm.eqTrans eq.eqSymm

theorem Closed.action (cl : b.Closed M x P Q) (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (h : b.TagLaws M x P Q) (pair : kernelPair b.E b.e b.d T S R m H I J L ∈ theory M x)
    (cov : b.Translates M x P Q T m) (ha : b.Live M x a) (hj : lt j b.card ∈ theory M x) :
    (inst3 (b.operation P Q) (b.shifted T m a) j (var 0) ≐
      inst2 (b.move T m) (inst3 (b.operation P Q) a j (var 0)) (var 0)) ∈ theory M x := by
  obtain ⟨hw,read⟩ := result_spec ord P Q a j
  have left := (cov.witness ord ha hj (cl ha hj)).label ord (shifted_live ord pair hw)
  have right := (cov.respects ord pair h).move_label ord hw
  ipra_derive [left,right,read]
  exact ipra_chain [left,right.eqSymm,congrInst2 _ read (.eqRefl _)]

#print axioms Closed.symmetric
#print axioms Closed.action

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
