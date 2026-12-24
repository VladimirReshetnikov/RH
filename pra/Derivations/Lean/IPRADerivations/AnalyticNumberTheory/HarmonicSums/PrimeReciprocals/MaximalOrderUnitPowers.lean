import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectedUnitPowers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerNormDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitQuotientLift
import IPRADerivations.Algebra.FiniteAlgebra.TranslationExtensionSubgroup
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderUnitQuotient

/-! # The norm index bound from one unit whose powers detect fixed lifts -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r v : PTm 1}
variable {R : TranslationTable} {F G π K Z : PTm 2}

theorem CyclicInclusion.index_of_unit_powers (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (d : UnitProjection M x p.enlarged (transportMatrix p p S) n R F G π Z)
    (k : KernelNormLift M x p.enlarged (transportMatrix p p S) n R π K)
    (a : UnitColumn M x p.enlarged v) (fix : (read G (read π v) ≐ R.e) ∈ theory M x)
    (gap : FixedPowerGap M x p.enlarged (transportMatrix p p S) n π
      (projectedOrbit p.enlarged (transportMatrix p p S) v π)) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  have h := d.norm_cycle t a fix
  have data := d.quotient t k (h.subgroup d.group d.product) (d.norm_descent t h gap)
  exact c.index_of_unit_quotient f orig data (d.shifts t h gap fix)

#print axioms CyclicInclusion.index_of_unit_powers

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
