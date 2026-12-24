import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderSelectedProjection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOrbitQuotient

/-! # Bounding an image or quotient from the selected principal shifts -/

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

theorem SelectedProjection.card_le (proj : p.SelectedProjection q M x F G B n)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (ext : orderData q.E q.e q.d q.D ∈ theory M x)
    (c : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k)
    (f : (p.enlarged.tagImage F G).ProductCongruence M x k) :
    le (p.enlarged.tagImage F G).card n ∈ theory M x := by
  have h := (enlarged_maximal (p := p) ord).data
  exact tag_card_le ord ext (f.laws h c) (proj.euler ord c f)

theorem SelectedProjection.quotient_le {s : OrderProgram} {r : PTm 1}
    (proj : p.SelectedProjection q M x (orbitReader s p.enlarged G k) zero B n)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (ext : orderData q.E q.e q.d q.D ∈ theory M x)
    (g : ClassHom M x s p.enlarged r k G) :
    le (orbitQuotient s p.enlarged G k).card n ∈ theory M x :=
  proj.card_le ord ext g.cod g.quotient_congruence

#print axioms SelectedProjection.card_le
#print axioms SelectedProjection.quotient_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram
