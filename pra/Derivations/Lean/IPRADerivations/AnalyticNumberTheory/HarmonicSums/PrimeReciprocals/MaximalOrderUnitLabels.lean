import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabelProjection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderUnitPowers

/-! # A cyclic norm index bound from stable unit labels -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r v : PTm 1}
variable {L : PTm 1} {π K Z : PTm 2}

theorem CyclicInclusion.index_of_unit_labels (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (d : UnitLabels M x p.enlarged L π Z)
    (s : StableLabels M x p.enlarged (transportMatrix p p S) π)
    (k : KernelNormLift M x p.enlarged (transportMatrix p p S) n
      (unitTable p.enlarged L π Z) π K)
    (a : UnitColumn M x p.enlarged v)
    (fix : (read π (matMul (transportMatrix p p S) v p.d p.d one) ≐ read π v) ∈ theory M x)
    (gap : FixedPowerGap M x p.enlarged (transportMatrix p p S) n π
      (projectedOrbit p.enlarged (transportMatrix p p S) v π)) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  have u := d.projection c.cyclic.descent.periodic s
  exact c.index_of_unit_powers f orig u k a (u.change_trivial a fix) gap

#print axioms CyclicInclusion.index_of_unit_labels

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
