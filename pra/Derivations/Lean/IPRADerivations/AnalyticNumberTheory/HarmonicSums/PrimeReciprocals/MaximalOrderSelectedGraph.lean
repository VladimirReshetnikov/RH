import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderSelectedBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageGraph
import IPRADerivations.Foundations.GeneratedModels.GraphCoverSwap

/-! # Covering a graph in either coordinate of the projected image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram

open_ipra
open ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {B n k : PTm 1} {F G : PTm 2}
variable {V : PTm 2} {w y r : PTm 1}

theorem SelectedProjection.graph (proj : p.SelectedProjection q M x F G B n)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (ext : orderData q.E q.e q.d q.D ∈ theory M x)
    (c : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k)
    (f : (p.enlarged.tagImage F G).ProductCongruence M x k)
    (rows : ∀ i, lt i n ∈ theory M x →
      (p.enlarged.tagImage F G).Occurs M x (inst2 V i w) i)
    (point : (p.enlarged.tagImage F G).Occurs M x y r) :
    BoundedClasses.graphCovered M x V n w y r :=
  ClassImage.graph_covered (enlarged_maximal (p := p) ord).data
    (proj.card_le ord ext c f) rows point

theorem SelectedProjection.graph_swap (proj : p.SelectedProjection q M x F G B n)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (ext : orderData q.E q.e q.d q.D ∈ theory M x)
    (c : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k)
    (f : (p.enlarged.tagImage F G).ProductCongruence M x k)
    (rows : ∀ i, lt i n ∈ theory M x →
      (p.enlarged.tagImage F G).Occurs M x i (inst2 V i w))
    (point : (p.enlarged.tagImage F G).Occurs M x r y) :
    BoundedClasses.graphCovered M x V n w y r := by
  have h := (enlarged_maximal (p := p) ord).data
  exact BoundedClasses.graphCovered_of_swap (proj.card_le ord ext c f)
    (fun i hi => (rows i hi).hasPair h) (point.hasPair h)

#print axioms SelectedProjection.graph
#print axioms SelectedProjection.graph_swap

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram
