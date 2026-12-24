import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedClassWitness
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatchedClassStability

/-! # Unit choices determine a stable ideal for every fixed class and label -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {S n A B r k i j w γ a h m : PTm 1} {T : PTm 2} {W : PTm 3}

/-- Data needed to recover the address and its label after contraction. -/
structure MatchedClass (M : PRAModel) (x : M.V) (p : OrderProgram)
    (S n k i j w γ : PTm 1) : Prop where
  active : p.Active M x j
  witness : AdjustedWitness M x p S (crossMultiplier p S n i j) (crossMultiplier p S n j i) w γ
  stable : MapsIdeal M x (twistedKernel p k i j γ) (twistedKernel p k i j γ) p.d S

theorem PeriodicAction.matched_class (t : PeriodicAction M x p S n)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (maximal : p.Maximal M x)
    (f : Separates M x p.E S p.d n A B r)
    (u : UnitChoices M x p S n h m T W)
    (hi : p.Active M x i)
    (fi : (inst2 (periodicClassAction p S k) i (var 0) ≐ i) ∈ theory M x)
    (ha : lt a m ∈ theory M x) :
    let j := inst2 (unitReference p S n k T) i (var 0)
    let z := inst3 (matchedUnitReader p S n k T W) i a (var 0)
    MatchedClass M x p S n k i j z (matchedColumn p S n i j z) := by
  obtain ⟨hj,fj,iη,iθ,tags⟩ := t.fixed_tag_pair T c hi fi maximal
  dsimp only
  rw [matchedUnitReader_at]
  have data := t.matched_witness c maximal f hi hj fi fj (u.choose iη iθ tags ha)
  exact ⟨hj,data,t.matched_stable c hi hj fi fj data⟩

#print axioms PeriodicAction.matched_class

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
