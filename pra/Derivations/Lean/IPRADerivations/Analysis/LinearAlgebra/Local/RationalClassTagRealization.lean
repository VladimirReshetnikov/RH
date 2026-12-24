import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabelOperation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassLabelPairs

/-! # Recovering both requested tags from any witness

Decoding the computed label gives a canonical witness. Only its
two tag values must agree with the original class. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1}
  {P Q : PTm 3} {u w : PTm 1}

def Produces (b : ClassImage) (M : PRAModel) (x : M.V) (P Q : PTm 3) (a u w : PTm 1) : Prop :=
  (inst2 b.F w (var 0) ≐ inst3 P a u (var 0)) ∈ theory M x ∧
  (inst2 b.G w (var 0) ≐ inst3 Q a u (var 0)) ∈ theory M x

def result (b : ClassImage) (P Q : PTm 3) (a j : PTm 1) :=
  b.decode (inst3 (b.operation P Q) a j (var 0))

theorem result_spec (ord : orderData b.E b.e b.d b.D ∈ theory M x) (P Q : PTm 3) (a j : PTm 1) :
    (classBit b.E b.e b.d b.D (b.result P Q a j) ≐ one) ∈ theory M x ∧
    (b.label (b.result P Q a j) ≐ inst3 (b.operation P Q) a j (var 0)) ∈ theory M x := by
  rw [← LeanProofs.IPRA.Foundations.GeneratedModels.mem_and_iff]
  exact ipra_fact [ord] => decode_spec ord (operation_lt ord P Q a j)

theorem Produces.label (hit : b.Produces M x P Q a (b.decode j) w)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (on : (classBit b.E b.e b.d b.D w ≐ one) ∈ theory M x) :
    (inst3 (b.operation P Q) a j (var 0) ≐ b.label w) ∈ theory M x :=
  ipra_fact [ord,on,f := hit.1,g := hit.2] => operation_eq ord on f g

theorem Produces.result (hit : b.Produces M x P Q a (b.decode j) w)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) (on : (classBit b.E b.e b.d b.D w ≐ one) ∈ theory M x) :
    b.Produces M x P Q a (b.decode j) (b.result P Q a j) := by
  obtain ⟨active,read⟩ := result_spec ord P Q a j
  have tags := ipra_fact [ord,active,on,read,eq := hit.label ord on] =>
    (label_iff ord active on).iffMp (read.eqTrans eq)
  exact ⟨ipra_fact [tags,f := hit.1] => tags.andE₁.eqTrans f,
    ipra_fact [tags,g := hit.2] => tags.andE₂.eqTrans g⟩

#print axioms result_spec
#print axioms Produces.label
#print axioms Produces.result

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
