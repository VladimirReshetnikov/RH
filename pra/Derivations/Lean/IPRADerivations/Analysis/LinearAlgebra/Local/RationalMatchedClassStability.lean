import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAddressMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedStability
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalContractedKernelAddress
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedAddressUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelActionStep

/-! # A matched pair of fixed classes gives a stable twisted kernel -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalImageTransport (integer_scale)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n k i j w γ : PTm 1}

theorem PeriodicAction.matched_stable (t : PeriodicAction M x p S n)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hi : p.Active M x i) (hj : p.Active M x j)
    (fi : (inst2 (normReader p p (actionReader S p.d) one k) i (var 0) ≐ i) ∈ theory M x)
    (fj : (inst2 (normReader p p (actionReader S p.d) one k) j (var 0) ≐ j) ∈ theory M x)
    (h : AdjustedWitness M x p S (crossMultiplier p S n i j) (crossMultiplier p S n j i) w γ) :
    MapsIdeal M x (twistedKernel p k i j γ) (twistedKernel p k i j γ) p.d S := by
  obtain ⟨a,eq⟩ := t.fixed_class_basis c hi fi
  obtain ⟨b,eq'⟩ := t.fixed_class_basis c hj fj
  have u := member_homothety t.source a (t.ideal a) eq
  have v := member_homothety t.source b (t.ideal b) eq'
  intro Y y
  refine h.stable t (c.reference_full (p := p) t.source hi hj) ?_ y
  intro Z z
  exact t.kernel_step a b u v (c.read hj)
    ⟨ipra_fact [ord := t.source] => integer_scale k ord.andE₂.andE₂.andE₁,c.modulus.contains hj⟩ z

#print axioms PeriodicAction.matched_stable

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
