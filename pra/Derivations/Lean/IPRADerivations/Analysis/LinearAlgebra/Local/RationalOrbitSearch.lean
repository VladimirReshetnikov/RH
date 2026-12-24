import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWordIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedWord
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCosetTest

/-! # A bounded membership test for the balanced subgroup -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory boxPairLimit)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open LeanProofs.IPRA.Foundations.BoundedSyntax (leastAt_le leastAt_hit)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V H : PTm 2} {S n q v : PTm 1}

theorem OrbitGapBound.find (bound : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (u : SeedUnits M x p V q) (a : UnitColumn M x p v)
    (h : BalancedOrbit M x p S n q V v) :
    lt (read (orbitWordIndex p S n q V H) v) (boxPairLimit n q (succ (read H v))) ∈ theory M x := by
  obtain ⟨w,hw,r⟩ := h.word t u a bound
  have hit := (orbitFormula_iff p S n q V H v w).mpr r
  rw [orbitWordIndex_at]
  ipra_derive [hw,hit]
  exact lt_of_le_of_lt (leastAt_le (orbitFormula p S n q V H)
    (boxPairLimit n q (succ (read H v))) ![v,var 0] (j := w) hit) hw

theorem orbitRead_at_index (inside :
    lt (read (orbitWordIndex p S n q V H) v) (boxPairLimit n q (succ (read H v))) ∈ theory M x) :
    OrbitRead M x p S n q V v (succ (read H v)) (read (orbitWordIndex p S n q V H) v) := by
  rw [orbitWordIndex_at] at inside ⊢
  apply (orbitFormula_iff p S n q V H v _).mp
  ipra_derive [inside]
  exact leastAt_hit (orbitFormula p S n q V H) (boxPairLimit n q (succ (read H v))) ![v,var 0] inside

theorem OrbitGapBound.membership (bound : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (u : SeedUnits M x p V q) :
    UnitMembership M x p (BalancedOrbit M x p S n q V) (orbitTest p S n q V H) := by
  intro v a
  rw [orbitTest_at]
  exact ⟨fun h => ((orbitRead_iff t.source).mp (orbitRead_at_index h)).balanced,
    bound.find t u a⟩

#print axioms OrbitGapBound.find
#print axioms orbitRead_at_index
#print axioms OrbitGapBound.membership

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
