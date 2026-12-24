import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageValues

/-! # Choosing active preimages of distinct class values

Decode the label of a value to get a representative in its fiber.
Distinct labels give distinct representatives for any class map. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {G : PTm 2} {i j a : PTm 1}

abbrev imageLift (p : OrderProgram) (G : PTm 2) : PTm 2 :=
  (p.values G).decoder

theorem imageLift_spec (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hi : lt i (p.values G).card ∈ theory M x) :
    p.Active M x (inst2 (p.imageLift G) i (var 0)) ∧
      (inst2 G (inst2 (p.imageLift G) i (var 0)) (var 0) ≐
        inst2 (p.imageReader G) i (var 0)) ∈ theory M x := by
  rw [imageLift,ClassImage.decoder_at,image_at]
  refine ⟨(ClassImage.at_index (d := p.values G) ord hi).1,?_⟩
  ipra_derive []
  exact .eqRefl _

theorem imageLift_injective (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hi : lt i (p.values G).card ∈ theory M x) (hj : lt j (p.values G).card ∈ theory M x)
    (eq : (inst2 (p.imageLift G) i (var 0) ≐ inst2 (p.imageLift G) j (var 0)) ∈ theory M x) :
    (i ≐ j) ∈ theory M x := by
  apply image_injective ord hi hj
  rw [imageReader,pullTag_at,pullTag_at]
  exact ipra_fact [eq] => congrInst2 G eq (.eqRefl (var 0))

theorem imageLift_surj (ord : orderData p.E p.e p.d p.D ∈ theory M x) (ha : p.Active M x a) :
    ∃ i, lt i (p.values G).card ∈ theory M x ∧
      (inst2 G (inst2 (p.imageLift G) i (var 0)) (var 0) ≐ inst2 G a (var 0)) ∈ theory M x := by
  refine ⟨(p.values G).label a,ClassImage.in_range (d := p.values G) ord ha,?_⟩
  rw [imageLift,ClassImage.decoder_at]
  have h := image_read ord G ha
  rwa [image_at] at h

#print axioms imageLift_spec
#print axioms imageLift_injective
#print axioms imageLift_surj

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram
