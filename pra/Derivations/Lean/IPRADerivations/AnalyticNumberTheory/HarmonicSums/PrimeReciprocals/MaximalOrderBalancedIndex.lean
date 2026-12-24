import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedOrbitGenerator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedRotation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitHeightDescent
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderUnitClasses

/-! # A cyclic norm index bound from balanced orbit generators -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m L : PTm 1}
variable {V H : PTm 2}

theorem CyclicInclusion.index_of_balanced_units (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (u : SeedUnits M x p.enlarged V m) (pos : le one m ∈ theory M x)
    (bound : OrbitGapBound M x p.enlarged (transportMatrix p p S) n m V H)
    (step : UnitShortening M x p.enlarged
      (BalancedOrbit M x p.enlarged (transportMatrix p p S) n m V) L) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  have h := t.balanced_subgroup V m
  have test : UnitMembership M x p.enlarged
      (BalancedOrbit M x p.enlarged (transportMatrix p p S) n m V)
      (orbitTest p.enlarged (transportMatrix p p S) n m V H) := bound.membership t u
  obtain ⟨a,fix,gap⟩ := u.distinguished t bound pos
  exact c.index_of_unit_classes f orig (h.congruence t) (h.comparison t.source test)
    (h.reduction t test step) (t.balanced_stable V m) (bound.kernel_lift t u) a fix gap

#print axioms CyclicInclusion.index_of_balanced_units

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
