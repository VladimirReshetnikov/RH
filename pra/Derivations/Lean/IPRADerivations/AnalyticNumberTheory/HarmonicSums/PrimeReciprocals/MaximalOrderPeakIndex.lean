import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakGapBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakDescent
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderBalancedIndex

/-! # The cyclic norm index from height estimates for a family of units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m : PTm 1}
variable {V : PTm 2} {B K T E J : PTm 1}

/-- Use tests on selected cells and single multiplications to supply both
the exponent bound and the height reduction for the unit classes. -/
theorem CyclicInclusion.index_of_peaks (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (u : SeedUnits M x p.enlarged V m) (pos : le one m ∈ theory M x)
    (bounds : PeakBounds M x p.enlarged (transportMatrix p p S) n m V B K T)
    (choose : ∀ {y}, UnitColumn M x p.enlarged y →
      ∃ i j, lt i n ∈ theory M x ∧ lt j m ∈ theory M x ∧
        let v := peakCell p.enlarged (transportMatrix p p S) n m V i j
        le (unitSize p.d p.enlarged.D v) E ∈ theory M x ∧ UnitContraction M x p.enlarged v y K J) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  exact c.index_of_balanced_units f orig u pos (bounds.exponents u t pos)
    (u.descent t pos bounds.inverse choose)

#print axioms CyclicInclusion.index_of_peaks

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
