import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlannedPeaks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlannedComparison
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderMatrixIndex

/-! # A cyclic index bound from the evaluation matrices alone -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m J B : PTm 1}

/-- Test the basis and a reconstruction at one specified precision.
The seeds, their product, and all bounds on them are derived. -/
theorem CyclicInclusion.index_of_evaluations (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (dim : (p.d ≐ two*(n*m)) ∈ theory M x) (count : le two (n*m) ∈ theory M x)
    (b : le one B ∈ theory M x) (T : PTm 1) (U W F : PTm 2) :
    let s := PeakPlan.choose p.enlarged (n*m) J B T
    let Q := s.Q (n*m) B
    let g := PlaceRows.orbit U W (transportMatrix p p S) p.d
    g.tests M x p.enlarged n m Q (J*Q) (Q*B) →
    g.recovers M x p.enlarged n m (s.R (n*m) B) →
    (∀ j, lt j m ∈ theory M x →
      PeakLayout M x g n m (inst2 F j (var 0)) p.d (n*m) s.X (J*Q) (pred n) j) →
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  intro s Q g tests recover layout
  have a := (PeakPlan.choose_precision p.enlarged J T count b).1
  obtain ⟨units,peaks⟩ :=
    a.peaks (U := U) (W := W) c.cyclic.descent.periodic F dim tests recover layout
  have pos := ipra_fact [hr := a.count] => OrderTactics.one_le_of_mul_right hr
  have e := ipra_fact [idn := a.identity,k := a.left] => le_trans idn k
  exact c.index_of_matrices (H := s.H) f orig units pos a.key e a.minimum a.growth b
    a.cap tests (a.recovery recover) peaks

#print axioms CyclicInclusion.index_of_evaluations

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
