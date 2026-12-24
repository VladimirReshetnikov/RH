import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePeakBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderPeakIndex

/-! # Bounding the cyclic index using evaluations at a single precision -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m : PTm 1}
variable {V : PTm 2} {g : PlaceSizes} {d : PeakSchedule}

/-- One common evaluation precision suffices for all products appearing
in descent and in the exponent bound. -/
theorem CyclicInclusion.index_of_places (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (u : SeedUnits M x p.enlarged V m) (pos : le one m ∈ theory M x)
    (h : PlaceComparison M x p.enlarged n m g)
    (budget : PlaceBudget M x p.enlarged g d)
    (peaks : PlacePeaks M x p.enlarged (transportMatrix p p S) n m V g d) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  have t := c.cyclic.descent.periodic
  exact c.index_of_peaks f orig u pos (peaks.bounds h budget u t) (peaks.choose h budget u t)

#print axioms CyclicInclusion.index_of_places

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
