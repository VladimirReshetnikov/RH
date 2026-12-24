import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackedFamily
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEvaluationMatrixBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderEvaluationIndex

/-! # The cyclic index from a basis test and one recovery matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m J B : PTm 1}

/-- The matrix is computed from U and W by composing their rows with
the action. Only basis tests and one approximate inverse are needed
at the chosen precision. -/
theorem CyclicInclusion.index_of_recovery (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (dim : (p.d ≐ two*(n*m)) ∈ theory M x) (count : le two (n*m) ∈ theory M x)
    (b : le one B ∈ theory M x) (T : PTm 1) (U W : PTm 2) :
    let s := PeakPlan.choose p.enlarged (n*m) J B T
    let Q := s.Q (n*m) B
    let g := PlaceRows.orbit U W (transportMatrix p p S) p.d
    g.tests M x p.enlarged n m Q (J*Q) (Q*B) →
    SquareRecovery M x p.enlarged (g.matrix p.d m) (s.R (n*m) B) →
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  intro s Q g tests recov
  have a := (PeakPlan.choose_precision p.enlarged J T count b).1
  have hm := ipra_fact [hr := a.count] => OrderTactics.one_le_of_mul_right hr
  have pos := ipra_fact [pow := a.power,hx := a.scale,h := a.enough] =>
    le_trans (pw_one_le hx _) (le_trans pow h)
  have ord := c.cyclic.descent.periodic.source
  have hf := ipra_fact [e := (UnitColumn.identity ord).size_pos ord] =>
    OrderTactics.one_le_of_mul_left e
  obtain ⟨ig,cap⟩ := tests.matrix_bounds dim hm
  obtain ⟨recovery,layout⟩ := (g.matrix_stacked dim).family (p := p.enlarged) (X := s.X)
    dim c.cyclic.positive hm pos hf ig cap recov
  exact c.index_of_evaluations f orig dim count b T U W _ tests recovery layout

#print axioms CyclicInclusion.index_of_recovery

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
