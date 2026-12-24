import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClassLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedIdentityUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitOrbitPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCorrection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedPowerGap

/-! # Express the norm lift and power gap in the original unit congruence -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (orbitProduct)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n H v w i : PTm 1}
variable {R : PTm 1 → PTm 1 → Prop} {T : PTm 3} {K : PTm 2}

/-- A norm lift in the identity class of a unit congruence. -/
def UnitKernelLift (M : PRAModel) (x : M.V) (p : OrderProgram) (S n : PTm 1)
    (R : PTm 1 → PTm 1 → Prop) (K : PTm 2) : Prop :=
  ∀ {v}, FixedUnit M x p S v → R p.e v →
    UnitColumn M x p (read K v) ∧ R p.e (read K v) ∧
      matEq (orbitProduct p.E p.e S p.d (read K v) n) v p.d one ∈ theory M x

/-- A nonempty proper prefix of the orbit product has no fixed unit in its class. -/
def UnitOrbitGap (M : PRAModel) (x : M.V) (p : OrderProgram) (S n v : PTm 1)
    (R : PTm 1 → PTm 1 → Prop) : Prop :=
  ∀ {i w}, lt i n ∈ theory M x → FixedUnit M x p S w →
    R (orbitProduct p.E p.e S p.d v i) w → (i ≐ zero) ∈ theory M x

theorem UnitCongruence.kernel_lift (h : UnitCongruence M x p R)
    (t : PeriodicAction M x p S n)
    (test : UnitComparison M x p R T) (red : UnitReduction M x p R H)
    (k : UnitKernelLift M x p S n R K) :
    let C := unitClasses p H T
    KernelNormLift M x p S n (unitTable p C.size C.label C.rep) C.label K := by
  intro C v a e
  have z := t.identity_fixed.column
  have r := (h.label_iff t.source test red a.column z).mp e
  obtain ⟨b,f,g⟩ := k a (h.symm a.column z r)
  exact ⟨b,(h.label_iff t.source test red b z).mpr (h.symm z b f),g⟩

theorem UnitCongruence.power_gap (h : UnitCongruence M x p R)
    (t : PeriodicAction M x p S n)
    (test : UnitComparison M x p R T) (red : UnitReduction M x p R H)
    (a : UnitColumn M x p v) (gap : UnitOrbitGap M x p S n v R) :
    let π := (unitClasses p H T).label
    FixedPowerGap M x p S n π (projectedOrbit p S v π) := by
  rintro π i hi ⟨w,b,e⟩
  rw [projectedOrbit_at] at e
  have u := a.prefix t i
  exact gap hi b (h.symm b.column u ((h.label_iff t.source test red b.column u).mp e))

#print axioms UnitCongruence.kernel_lift
#print axioms UnitCongruence.power_gap

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
