import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.LatticePowerDiscrepancy
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PowerThresholdGap

/-! # Comparing threshold counts from the same lattice

Only thresholds strictly below an occupied size are needed. Each
admissible mask selects a union of equally many classes, with
one full lattice and one error coefficient at a given threshold. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open BinaryDamping (powerExcess)
open ReciprocalThreshold (count)

def thresholdFamily (M : PRAModel) (x : M.V) (u : PTm 2) (K H d : PTm 1) (Q : PTm 2 → Prop) : Prop :=
  ∀ i, lt i K ∈ theory M x → ∀ v, le one v ∈ theory M x → lt v (inst2 u i (var 0)) ∈ theory M x →
    family M x d v H (fun t => ∃ a, Q a ∧ t = count a u K (var 0) v)

variable {M : PRAModel} {x : M.V} {a b u : PTm 2} {K H d : PTm 1} {Q : PTm 2 → Prop}

theorem thresholdFamily.power (data : thresholdFamily M x u K H d Q)
    (hd : le one d ∈ theory M x) (left : Q a) (right : Q b) :
    powerExcess M x u a b K H d := by
  intro i hi v hv low
  exact (data i hi v hv low).power hd ⟨a,left,rfl⟩ ⟨b,right,rfl⟩

#print axioms thresholdFamily.power

end LeanProofs.IPRA.Analysis.LatticeCount
