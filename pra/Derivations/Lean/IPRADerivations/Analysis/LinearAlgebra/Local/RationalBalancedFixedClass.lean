import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMonomialCycle
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSubgroup

/-! # The class of any one-row unit is fixed by the action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (padBox rotateBox)
open LeanProofs.IPRA.RectangularSums (subst_boxSum)
open RationalMatrixAlgebra (subst_matEq matMul matMul_congr_right matEq_trans matEq_symm)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

/-- A one-row product and its image under the action have the same
balanced class. The witnesses differ by rotation. -/
theorem SeedUnits.row_class (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (A : PTm 3) :
    UnitCoset M x p (BalancedOrbit M x p S n q V)
      (matMul S (monomial V A p.E p.e p.d q zero (var 0)) p.d p.d one)
      (monomial V A p.E p.e p.d q zero (var 0)) := by
  let D := padBox A (pred n)
  have a := monomial_unit t.source A zero u
  obtain ⟨r,eq⟩ := (a.action t).ratio a t.source
  refine ⟨_,r,⟨D,rotateBox D (pred n),t.cycle_sum D q,?_⟩,eq⟩
  ipra_derive [ord := t.source,eq,h := t.single_product V A q,rot := t.cycle_product V D q]
  have back := matEq_trans (matEq_symm rot) (matMul_congr_right S p.d p.d one h)
  ipra_alg_expr ord.andE₁.andE₁ with [h,back,eq]
  rw [back,eq]
  exact h

#print axioms SeedUnits.row_class

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
