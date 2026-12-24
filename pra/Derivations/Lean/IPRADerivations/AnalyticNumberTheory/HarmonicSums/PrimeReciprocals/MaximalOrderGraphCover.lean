import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageGraph
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderImageBound

/-! # Covering a graph and one more point by an arithmetic tag image

The two order programs and projection may depend on the extra
point. No bound on the lengths of their class lists is required. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram

open_ipra
open ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {B n : PTm 1} {F G : PTm 2} {P Q : PTm 3}
variable {V : PTm 2} {w y r : PTm 1}

theorem tag_cover (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ext : orderData q.E q.e q.d q.D ∈ theory M x)
    (law : (p.enlarged.tagImage F G).TagLaws M x P Q)
    (proj : p.EulerProjection q M x F G P Q B n)
    (rows : ∀ i, lt i n ∈ theory M x →
      (p.enlarged.tagImage F G).Occurs M x (inst2 V i w) i)
    (point : (p.enlarged.tagImage F G).Occurs M x y r) :
    BoundedClasses.graphCovered M x V n w y r :=
  ClassImage.graph_covered (enlarged_maximal (p := p) ord).data
    (tag_card_le ord ext law proj) rows point

#print axioms tag_cover

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram
