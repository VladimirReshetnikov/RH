import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedGenerator

/-! # Extracting a unit without losing the transformed height bound -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalGaugeMinimum (witnesses subst_witnesses balanced_generator balanceBound)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {F m C v u w J : PTm 1}

/-- The inverse unit returned by balancing. -/
def balancingUnit {n : ℕ} (E e d D v : PTm n) := sndT (witnesses E e d D v)

ipra_subst balancingUnit

theorem CoordinateAction.image_unit (a : CoordinateAction M x p.E F p.d m C)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (iF : integerRect F m p.d ∈ theory M x)
    (iv : integerRect v p.d one ∈ theory M x) (live : neg (vecZero v p.d) ∈ theory M x) :
    let w := balancingUnit p.E p.e p.d p.D v
    UnitColumn M x p w ∧ le (imageHeight F m p.d w)
      (imageCost p m C (balanceBound p.d p.D p.e) * imageHeight F m p.d v) ∈ theory M x := by
  have h := ipra_fact [ord,iv,live] => balanced_generator ord.andE₁ ord.andE₂.andE₁
    ord.andE₂.andE₂.andE₂.andE₁ iv ord.andE₂.andE₂.andE₂.andE₂ ord.andE₂.andE₂.andE₁ live
  obtain ⟨pair,rest⟩ := mem_and_iff.mp h
  obtain ⟨ib,tail⟩ := mem_and_iff.mp rest
  obtain ⟨nz,last⟩ := mem_and_iff.mp tail
  refine ⟨⟨ipra_fact [pair] => pair.andE₂.andE₁,?_⟩,
    a.balanced_image ord iF iv pair ib nz (mem_and_iff.mp last).2⟩
  ipra_derive [ord,pair]
  exact norm_of_inverse ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁
    (inverse_symm ord.andE₁.andE₁ pair)

#print axioms CoordinateAction.image_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
