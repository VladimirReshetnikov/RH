import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSubgroupLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitHeightDescent
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderUnitClasses

/-! # The cyclic norm index bound via a subgroup of integral units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (orbitProduct)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r v : PTm 1}
variable {H : PTm 1} {D B : PTm 2} {U : PTm 1 → Prop}

theorem CyclicInclusion.index_of_unit_subgroup (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (h : UnitSubgroup M x p.enlarged U)
    (s : ∀ {w}, UnitColumn M x p.enlarged w → U w →
      U (matMul (transportMatrix p p S) w p.d p.d one))
    (test : UnitMembership M x p.enlarged U D)
    (step : UnitShortening M x p.enlarged U H)
    (bound : UnitNormBound M x p.enlarged (transportMatrix p p S) n U B)
    (a : UnitColumn M x p.enlarged v)
    (fix : U (unitRatio p.enlarged v (matMul (transportMatrix p p S) v p.d p.d one)))
    (gap : ∀ {i w}, lt i n ∈ theory M x →
      FixedUnit M x p.enlarged (transportMatrix p p S) w →
      U (unitRatio p.enlarged
        (orbitProduct p.enlarged.E p.enlarged.e (transportMatrix p p S) p.d v i) w) →
        (i ≐ zero) ∈ theory M x) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  have r := h.congruence t
  have e := (h.coset_iff t.source a (a.action t)).mpr fix
  exact c.index_of_unit_classes f orig r (h.comparison t.source test) (h.reduction t test step)
    (stable_cosets t s) (h.kernel_lift t test bound) a (r.symm a (a.action t) e)
    (h.power_gap t a gap)

#print axioms CyclicInclusion.index_of_unit_subgroup

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
