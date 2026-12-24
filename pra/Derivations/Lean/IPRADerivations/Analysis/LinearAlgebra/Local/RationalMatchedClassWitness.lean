import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAddressWitness
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedWitness
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedMatch

/-! # An adjusted orbit witness at a fixed ideal class and its reference -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {S n A B r k i j w γ a h m : PTm 1} {T : PTm 2} {W : PTm 3}

theorem PeriodicAction.matched_witness (t : PeriodicAction M x p S n)
    (c : ClassPresentations M x p.E p.e p.d p.D k)
    (maximal : p.Maximal M x)
    (f : Separates M x p.E S p.d n A B r)
    (hi : p.Active M x i) (hj : p.Active M x j)
    (fi : (inst2 (periodicClassAction p S k) i (var 0) ≐ i) ∈ theory M x)
    (fj : (inst2 (periodicClassAction p S k) j (var 0) ≐ j) ∈ theory M x)
    (link : UnitLink M x p S n (inst2 (fixedUnitReader p S n) i (var 0))
      (inst2 (fixedUnitReader p S n) j (var 0)) w) :
    AdjustedWitness M x p S (crossMultiplier p S n i j) (crossMultiplier p S n j i)
      w (matchedColumn p S n i j w) := by
  rw [fixedUnitReader_at,fixedUnitReader_at] at link
  obtain ⟨l,el⟩ := t.fixed_class_basis c hi fi
  obtain ⟨z,ez⟩ := t.fixed_class_basis c hj fj
  exact t.adjusted_witness f (member_homothety t.source l (t.ideal l) el)
    (member_homothety t.source z (t.ideal z) ez) (t.fixed_unit l el maximal).2
    (t.fixed_unit z ez maximal).2 link.integral link.live link.link

#print axioms PeriodicAction.matched_witness

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
