import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderEulerLower
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderTagUpper
import IPRADerivations.Foundations.GeneratedModels.SelectionExponentBound

/-! # Bounding the tag image using one projection between two orders

The upper estimate uses the tags of the base order. Project the
retained degree-one factors of the second order onto selected
factors of the base, with at most n preimages per selected factor.
The two Euler estimates then give a bound on the entire image. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram

open_ipra
open ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram}
variable {B n : PTm 1} {F G : PTm 2} {P Q : PTm 3}

def comparisonCut (p q : OrderProgram) (F G : PTm 2) (B n : PTm 1) :=
  let u := p.enlarged
  let v := q.enlarged
  let A := lowerCoefficient v.e v.d v.D B
  let C := upperCoefficient u.e u.d u.D (u.tagImage F G).card
  succ (A * pw (A * C) n)

def EulerProjection (p q : OrderProgram) (M : PRAModel) (x : M.V)
    (F G : PTm 2) (P Q : PTm 3) (B n : PTm 1) : Prop :=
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
    (b.orderedRows H).withPartners.TagFactors M x W N (b.orderedCount H two) F G P Q ∧
    WeightedSelection.Projects M x (a.orderedRows a.v).degreeTail V
      (b.orderedRows H).degreeTail W g I N n

theorem tag_card_le (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (ext : orderData q.E q.e q.d q.D ∈ theory M x)
    (law : (p.enlarged.tagImage F G).TagLaws M x P Q)
    (proj : p.EulerProjection q M x F G P Q B n) :
    le (p.enlarged.tagImage F G).card n ∈ theory M x := by
  obtain ⟨V,W,g,keep,factors,map⟩ := proj
  let L := p.comparisonCut q F G B n
  have size : le one L ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_succ _
  have lo := euler_lower (p := q) (V := V) (L := L) (B := B) ext keep
  have hi := euler_tags (p := p) (F := F) (G := G) (W := W) ord size law factors
  refine map.exponent_le ?_ lo hi
  ipra_derive []
  exact le_refl _

#print axioms tag_card_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram
