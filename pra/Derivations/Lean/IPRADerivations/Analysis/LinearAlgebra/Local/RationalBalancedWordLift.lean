import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRowRead
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedLift

/-! # Recovering a fixed unit by the norm of a decoded ratio -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm)
open RationalCyclicProduct (orbitProduct orbitProduct_congr)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {w b : PTm 1} {H : PTm 2}

theorem OrbitRead.fixed_lift (h : OrbitRead M x p S n q V v b w)
    (t : PeriodicAction M x p S n) (u : SeedUnits M x p V q)
    (bound : OrbitGapBound M x p S n q V H) (a : FixedUnit M x p S v) :
    UnitColumn M x p (wordRatio p V q b w) ∧
    BalancedOrbit M x p S n q V (wordRatio p V q b w) ∧
    matEq (orbitProduct p.E p.e S p.d (wordRatio p V q b w) n) v p.d one ∈ theory M x := by
  have r := (orbitRead_iff t.source).mp h
  obtain ⟨c,member,normeq⟩ := bound.row_lift u t a r.product r.weight
  obtain ⟨d,eq⟩ := u.word_ratio t.source b w
  refine ⟨d,(t.balanced_subgroup V q).congr c d (ipra_fact [eq] => matEq_symm eq) member,?_⟩
  ipra_derive [eq,normeq]
  exact matEq_trans (orbitProduct_congr p.E p.e S n eq) normeq

#print axioms OrbitRead.fixed_lift

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
