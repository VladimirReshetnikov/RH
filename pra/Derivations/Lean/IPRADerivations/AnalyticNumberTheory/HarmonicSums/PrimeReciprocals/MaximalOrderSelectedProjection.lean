import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableProductTags
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderImageBound

/-! # A projection tested only at selected principal shifts

Class multiplication transports both tags along every upper-table
shift. The projection therefore needs only the zero-label test on
selected factors, together with the degree and multiplicity bounds. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram

open_ipra
open ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def SelectedProjection (p q : OrderProgram) (M : PRAModel) (x : M.V)
    (F G : PTm 2) (B n : PTm 1) : Prop :=
  let u := p.enlarged
  let v := q.enlarged
  let L := p.comparisonCut q F G B n
  let H := pw two L
  let a := lowerTable v.E v.e v.d v.D H
  let b := upperTable u.E u.e u.d u.D (u.tagImage F G).card L
  let I := a.orderedCount a.v one
  let N := b.orderedCount H one
  ∃ V W g : PTm 2,
    (∀ t, lt t I ∈ theory M x → le (two + B) ((a.orderedRows a.v).modulus t) ∈ theory M x →
      WeightedSelection.selected M x V t (var 0)) ∧
    (∀ t, lt t (b.orderedCount H two) ∈ theory M x → lt t N ∈ theory M x →
      WeightedSelection.selected M x W t (var 0) →
      ((b.tagImage F G).label ((b.orderedRows H).withPartners.step t b.principal) ≐ zero)
        ∈ theory M x) ∧
    WeightedSelection.Projects M x (a.orderedRows a.v).degreeTail V
      (b.orderedRows H).degreeTail W g I N n

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {B n k : PTm 1} {F G : PTm 2}

theorem SelectedProjection.euler (proj : p.SelectedProjection q M x F G B n)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (c : ClassPresentations M x p.enlarged.E p.enlarged.e p.enlarged.d p.enlarged.D k)
    (f : (p.enlarged.tagImage F G).ProductCongruence M x k) :
    p.EulerProjection q M x F G ((p.enlarged.tagImage F G).productTag k F)
      ((p.enlarged.tagImage F G).productTag k G) B n := by
  obtain ⟨V,W,g,keep,sel,map⟩ := proj
  let u := p.enlarged
  let L := p.comparisonCut q F G B n
  let r := (u.tagImage F G).card
  let b := upperTable u.E u.e u.d u.D r L
  have h := OrderProgram.enlarged_maximal (p := p) ord
  have cap := (euler_capacity (M := M) (x := x) u.E u.e u.d u.D
    (RationalMatrixAlgebra.identityMat u.d) r L (classSurfaceCost u.e u.d u.D)).1
  refine ⟨V,W,g,keep,?_,map⟩
  exact ordered_product_tags (b := b) (B := pw two L) (F := F) (G := G) (W := W)
    h.data (ipra_fact [o := h.data] => order_ideal o) cap (maximal_of_all (b := b) h.test) c f sel

#print axioms SelectedProjection.euler

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram
