import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNormPreimage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClassLifts

/-! # Subgroup norm preimages and fixed lifts in the coset relation -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (orbitProduct)
open RationalMatrixAlgebra (matEq)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n v w u i H : PTm 1}
variable {U : PTm 1 → Prop} {D B : PTm 2}

/-- Only fixed units of the subgroup need a preimage there. The bound may depend
on the input, and the preimage need not be unique. -/
def UnitNormBound (M : PRAModel) (x : M.V) (p : OrderProgram) (S n : PTm 1)
    (U : PTm 1 → Prop) (B : PTm 2) : Prop :=
  ∀ {v}, FixedUnit M x p S v → U v →
    ∃ u, UnitColumn M x p u ∧ U u ∧ le (height u p.d) (read B v) ∈ theory M x ∧
      matEq (orbitProduct p.E p.e S p.d u n) v p.d one ∈ theory M x

theorem UnitSubgroup.kernel_lift (h : UnitSubgroup M x p U) (t : PeriodicAction M x p S n)
    (test : UnitMembership M x p U D) (bound : UnitNormBound M x p S n U B) :
    UnitKernelLift M x p S n (UnitCoset M x p U) (liftWord p S n D B) := by
  intro v a e
  obtain ⟨u,b,hu,cap,eq⟩ := bound a ((h.coset_one t a.column).mp e)
  obtain ⟨z,hz,f⟩ := h.search t.source test b hu cap eq
  exact ⟨z,(h.coset_one t z).mpr hz,f⟩

theorem UnitSubgroup.power_gap (h : UnitSubgroup M x p U) (t : PeriodicAction M x p S n)
    (a : UnitColumn M x p v)
    (gap : ∀ {i w}, lt i n ∈ theory M x → FixedUnit M x p S w →
      U (unitRatio p (orbitProduct p.E p.e S p.d v i) w) → (i ≐ zero) ∈ theory M x) :
    UnitOrbitGap M x p S n v (UnitCoset M x p U) := by
  intro i w hi b e
  exact gap hi b ((h.coset_iff t.source (a.prefix t i) b.column).mp e)

#print axioms UnitSubgroup.kernel_lift
#print axioms UnitSubgroup.power_gap

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
