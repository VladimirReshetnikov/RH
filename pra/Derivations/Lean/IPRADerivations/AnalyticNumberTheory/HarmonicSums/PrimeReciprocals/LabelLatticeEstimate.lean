import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.LatticeThresholdGap
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.LabelCountEstimate

/-! # From lattice partitions to prefix estimates for Euler labels

Fix a target label i. The masks selecting entries that send j to i
share a lattice for all starting labels j, including zero. Two
applications of the power bound control both truncated differences. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted indicator)
open GeneratedModels (theory)
open LatticeCount (thresholdFamily)
open ModelCompleteness (PRAModel)
open RationalFiniteSum (dyadicCost)

def labelLattices (M : PRAModel) (x : M.V) (u : PTm 2) (A : PTm 3) (r K H e : PTm 1) : Prop :=
  ∀ i, lt i r ∈ theory M x → thresholdFamily M x u K H e
    (fun a => ∃ j, lt j r ∈ theory M x ∧ a = indicator (labelColumn A j) i)

variable {M : PRAModel} {x : M.V} {u : PTm 2} {A : PTm 3} {r K C H e : PTm 1}

theorem labelLattices.counts (data : labelLattices M x u A r K H e)
    (he : le one e ∈ theory M x) : labelCountBound M x u A r K H e := by
  intro i j hi hj
  have hz : lt zero r ∈ theory M x := ipra_fact [hj] => lt_of_le_of_lt (zero_le j) hj
  exact ⟨(data i hi).power he ⟨j,hj,rfl⟩ ⟨zero,hz,rfl⟩,
    (data i hi).power he ⟨zero,hz,rfl⟩ ⟨j,hj,rfl⟩⟩

theorem ordinaryPrefix.of_lattices (h : sorted M x u K)
    (size : ∀ l, lt l K ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (rank : ∀ l, lt l K ∈ theory M x → lt l (C * inst2 u l (var 0)) ∈ theory M x)
    (hH : le one H ∈ theory M x) (he : le one e ∈ theory M x)
    (data : labelLattices M x u A r K H e) :
    ordinaryPrefix M x u A r K (dyadicCost H e + num 3*C) :=
  ordinaryPrefix.of_counts h size rank hH he (data.counts he)

#print axioms labelLattices.counts
#print axioms ordinaryPrefix.of_lattices

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
