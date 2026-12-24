import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPrecision
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderPlaceIndex

/-! # The cyclic index from a family of integral row pairs -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m : PTm 1}
variable {V : PTm 2} {g : PlaceRows} {L K X Y H B : PTm 1}

/-- A cyclic index bound using tests on basis pairs at a specified
precision, detection of unit heights and peaks on the chosen seeds. -/
theorem CyclicInclusion.index_of_rows (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (u : SeedUnits M x p.enlarged V m) (pos : le one m ∈ theory M x)
    (k : le one K ∈ theory M x) (e : le (unitSize p.d p.enlarged.D p.enlarged.e) K ∈ theory M x)
    (sep : le (PlaceScale.minimum K) X ∈ theory M x)
    (y : le one Y ∈ theory M x) (b : le one B ∈ theory M x) :
    let Z := rowPrecision K X Y H B
    let R := X * Z
    let Q := K * R
    le (two * L) (K * K * R) ∈ theory M x →
    g.tests M x p.enlarged n m Q L (Q * B) → g.detects M x p.enlarged n m R →
    PlacePeaks M x p.enlarged (transportMatrix p p S) n m V
      (g.sizes p.d K X Z B) (scaledPeaks K X Y Z H) →
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  intro Z R Q cap tests low peaks
  have ord := c.cyclic.descent.periodic.source
  obtain ⟨h,budget⟩ := g.at_precision (H := H) ord k e sep y b cap tests low
  exact c.index_of_places f orig u pos h budget peaks

#print axioms CyclicInclusion.index_of_rows

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
