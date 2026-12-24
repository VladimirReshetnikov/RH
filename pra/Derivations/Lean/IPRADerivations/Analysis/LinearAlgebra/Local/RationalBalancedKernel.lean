import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitSearch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitLiftProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedWordLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClassLifts

/-! # The norm lift on the balanced subgroup is primitive recursive -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V H : PTm 2} {S n q v : PTm 1}

theorem OrbitGapBound.kernel_lift (bound : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n) (u : SeedUnits M x p V q) :
    UnitKernelLift M x p S n (UnitCoset M x p (BalancedOrbit M x p S n q V))
      (orbitLiftWord p S n q V H) := by
  intro v a hv
  have g := t.balanced_subgroup V q
  have h := (g.coset_one t a.column).mp hv
  have r := orbitRead_at_index (bound.find t u a.column h)
  obtain ⟨c,hc,eq⟩ := r.fixed_lift t u bound a
  rw [orbitLiftWord_at]
  exact ⟨c,(g.coset_one t c).mpr hc,eq⟩

#print axioms OrbitGapBound.kernel_lift

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
