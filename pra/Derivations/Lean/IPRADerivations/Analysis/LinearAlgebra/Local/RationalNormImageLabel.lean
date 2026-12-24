import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassNormProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageMembers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationWeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeIndexEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorTest

/-! # Recognizing a norm class by inclusion and equal index -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1}
open RationalCosetCode (latticeMem columnsIn columns_of_factor sameLattice_of_index)
open RationalIntegralAdjugate (weight)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

theorem class_of_inclusion (ord : orderData q.E q.e q.d q.D ∈ theory M x)
    (a : fullIdeal q.E B q.d ∈ theory M x) (b : fullIdeal q.E J q.d ∈ theory M x)
    (inc : columnsIn B J q.d q.d ∈ theory M x)
    (eq : (weight B q.d ≐ weight J q.d) ∈ theory M x) :
    (classIndex q.E q.e q.d q.D J ≐ classIndex q.E q.e q.d q.D B) ∈ theory M x := by
  ipra_derive [ord,a,b,inc,eq]
  have s := sameLattice_of_index a.andE₁ a.andE₂.andE₁ b.andE₁ inc eq
  exact class_of_columns ord b a (columns_of_factor b.andE₁ b.andE₂.andE₁
    ord.andE₂.andE₂.andE₂.andE₂ a.andE₁ s.andE₂.andE₁ s.andE₂.andE₂.andE₂) inc

/-- The presentation may use a modulus unrelated to the one in the reader.
The weight comparison is on the original ideals, before taking classes. -/
theorem RelativeNorm.label {X Y m : PTm 1} (h : RelativeNorm M x p q ν n)
    (dim : (p.d ≐ n * q.d) ∈ theory M x) (c : ClassPresentations M x p.E p.e p.d p.D k)
    (b : fullIdeal p.E B p.d ∈ theory M x) (j : fullIdeal q.E J q.d ∈ theory M x)
    (pres : IdealPresentation M x p.E p.e p.d B m m X Y)
    (mem : latticeMem B p.d (scaleMat (natCode m) p.e p.d one) ∈ theory M x)
    (test : ∀ {V}, InIdeal M x B p.d V → latticeMem J q.d (inst2 ν V (var 0)) ∈ theory M x)
    (size : (weight J q.d ≐ weight B p.d) ∈ theory M x) :
    (normAddress p q ν n k (classIndex p.E p.e p.d p.D B) ≐
      classIndex q.E q.e q.d q.D J) ∈ theory M x := by
  have ord := h.source
  have g := h.presentation_image b pres mem
  have eq := ipra_fact [ord,size,w := presentation_weight ord b mem pres,
      iy := pres.integral.2,hm := pres.positive,t := h.image_index dim pres] =>
    ipra_chain [size,w,← order_kernel_weight ord iy hm,← t]
  have same := class_of_inclusion h.target j g.full (g.columns h.target j test) eq
  have on := ipra_fact [ord,b] => (class_list ord b).andE₂.andE₁
  have read := g.address h c on (by ipra_derive []; exact .eqRefl _)
  exact ipra_fact [read,same] => read.eqTrans same

#print axioms class_of_inclusion
#print axioms RelativeNorm.label

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
