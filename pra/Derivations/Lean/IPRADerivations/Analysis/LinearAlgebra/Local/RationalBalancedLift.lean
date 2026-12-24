import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedOrbitNorm

/-! # Lifting a fixed element of the balanced subgroup by its first row -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (orbitProduct)
open LeanProofs.IPRA.RectangularSums (boxSum)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

/-- A concrete norm preimage from any two balanced witnesses for a fixed unit. -/
theorem OrbitGapBound.row_lift (u : SeedUnits M x p V q)
    (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (a : FixedUnit M x p S v)
    (hp : matEq (orbitMonomial V A p.E p.e S p.d q n (var 0))
      (algMul p.E p.d v (orbitMonomial V B p.E p.e S p.d q n (var 0))) p.d one ∈ theory M x)
    (ht : (boxSum A n q (var 0) ≐ boxSum B n q (var 0)) ∈ theory M x) :
    UnitColumn M x p (rowRatio p V A B q) ∧
    BalancedOrbit M x p S n q V (rowRatio p V A B q) ∧
    matEq (orbitProduct p.E p.e S p.d (rowRatio p V A B q) n) v p.d one ∈ theory M x :=
  ⟨(u.row_ratio t.source A B).1,u.balanced_row t (b.equal_first t a hp ht),
    b.norm_row_ratio u t a hp⟩

theorem BalancedOrbit.fixed_lift (h : BalancedOrbit M x p S n q V v)
    (t : PeriodicAction M x p S n) (u : SeedUnits M x p V q)
    (b : OrbitGapBound M x p S n q V H) (a : FixedUnit M x p S v) :
    ∃ w, UnitColumn M x p w ∧ BalancedOrbit M x p S n q V w ∧
      matEq (orbitProduct p.E p.e S p.d w n) v p.d one ∈ theory M x := by
  obtain ⟨A,B,ht,hp⟩ := h
  exact ⟨_,b.row_lift u t a hp ht⟩

#print axioms OrbitGapBound.row_lift
#print axioms BalancedOrbit.fixed_lift

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
