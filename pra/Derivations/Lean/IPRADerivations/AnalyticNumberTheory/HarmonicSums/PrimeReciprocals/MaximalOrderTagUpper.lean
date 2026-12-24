import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableTagBalance
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderSymmetricUpper

/-! # An Euler upper bound from two tag programs

The exponent counts the distinct pairs on a fixed table. Local
identities and the forward shifts suffice to construct the balanced
action on the sieve table for every positive exponent L. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {L : PTm 1} {F G W : PTm 2} {P Q : PTm 3}

def OrderProgram.tagImage (p : OrderProgram) (F G : PTm 2) : ClassImage :=
  ⟨p.E,p.e,p.d,p.D,F,G⟩

theorem OrderProgram.euler_tags (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (size : le one L ∈ theory M x) :
    let q := p.enlarged
    let c := q.tagImage F G
    let b := upperTable q.E q.e q.d q.D c.card L
    let H := pw two L
    let g := (b.orderedRows H).degreeTail
    let N := b.orderedCount H one
    c.TagLaws M x P Q →
    (b.orderedRows H).withPartners.TagFactors M x W N (b.orderedCount H two) F G P Q →
    le (pw (WeightedSelection.weight g W N (var 0)) c.card)
      (upperCoefficient q.e q.d q.D c.card * L *
        pw (WeightedSelection.denominator g N (var 0)) c.card) ∈ theory M x := by
  intro q c b H g N law factors
  have h := OrderProgram.enlarged_maximal (p := p) ord
  have o : orderData c.E c.e c.d c.D ∈ theory M x := h.data
  have rank := ipra_fact [o] => ClassImage.card_pos o
  let A := RationalMatrixAlgebra.identityMat q.d
  let C := classSurfaceCost q.e q.d q.D
  have cap := (euler_capacity (M := M) (x := x) q.E q.e q.d q.D A c.card L C).1
  have wide := ipra_fact [data := h.data,cap,width := euler_width h.data size rank A C] =>
    le_trans (class_seed_bound data) (le_trans cap width)
  obtain ⟨balance,action⟩ := ordered_tags (b := b) (B := H) h.data
    (ipra_fact [data := h.data] => order_ideal data) cap (maximal_of_all (b := b) h.test)
    (euler_positive h.data A c.card L C) wide law factors
  exact OrderProgram.euler_upper (p := p) ord size rank balance action

#print axioms OrderProgram.euler_tags

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
