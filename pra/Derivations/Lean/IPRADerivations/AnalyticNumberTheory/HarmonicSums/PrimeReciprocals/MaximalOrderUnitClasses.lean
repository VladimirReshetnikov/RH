import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClassLifts
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderUnitLabels

/-! # A cyclic norm index bound from bounded reduction of units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r v : PTm 1}
variable {H : PTm 1} {K : PTm 2} {T : PTm 3} {R : PTm 1 → PTm 1 → Prop}

theorem CyclicInclusion.index_of_unit_classes (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (h : UnitCongruence M x p.enlarged R)
    (test : UnitComparison M x p.enlarged R T) (red : UnitReduction M x p.enlarged R H)
    (s : StableCongruence M x p.enlarged (transportMatrix p p S) R)
    (k : UnitKernelLift M x p.enlarged (transportMatrix p p S) n R K)
    (a : UnitColumn M x p.enlarged v)
    (fix : R (matMul (transportMatrix p p S) v p.d p.d one) v)
    (gap : UnitOrbitGap M x p.enlarged (transportMatrix p p S) n v R) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  exact c.index_of_unit_labels f orig (h.labels t.source test red)
    (h.stable_labels t test red s) (h.kernel_lift t test red k) a
    ((h.label_iff t.source test red (a.action t) a).mpr fix) (h.power_gap t test red a gap)

#print axioms CyclicInclusion.index_of_unit_classes

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
