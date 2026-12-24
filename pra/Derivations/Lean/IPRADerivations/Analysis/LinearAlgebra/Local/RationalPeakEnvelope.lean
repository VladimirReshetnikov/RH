import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakColumn

/-! # Two evaluation bounds from a weighted column bound -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianL1 (norm1)
open RationalRowEvaluation (evaluate)
open RationalTailScale (tail_cancel)

def PlaceRows.size (g : PlaceRows) (d i j v : PTm 1) :=
  norm1 (evaluate (g.real i j) (g.imag i j) d v)

/-- A common bound on a seed at every place, and a bound smaller by
a factor X^r outside the selected place. Both are in integer units. -/
structure SeedEnvelope (M : PRAModel) (x : M.V) (g : PlaceRows)
    (n q d r X L i j v : PTm 1) : Prop where
  cap : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
    le (g.size d k l v) (L * pw X (pred r)) ∈ theory M x
  other : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
    ((k ≐ i) ∈ theory M x ∧ (l ≐ j) ∈ theory M x) ∨ le (X * g.size d k l v) L ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {n q G d r X L i j Q R J B v : PTm 1}
variable {H : PTm 1}

theorem PeakTests.envelope_of_bound (a : PeakTests M x p g n q r X Q R J B)
    (h : PeakLayout M x g n q G p.d r X (J*Q) i j)
    (bound : ∀ {k l t}, g.weighs M x (peakMatrix G X r) p.d t k l →
      le (t * g.size p.d k l v) (H * pw X (pred r)) ∈ theory M x) :
    SeedEnvelope M x g n q p.d r X H i j v := by
  constructor
  · intro k l hk hl
    have high := bound ((a.weighted h).read k l hk hl)
    exact ipra_fact [high] => le_congr (one_mul _) (.eqRefl _) high
  · intro k l hk hl
    rcases h.other k l hk hl with same | ⟨u,w,pair⟩
    · exact .inl same
    have size := ipra_fact [dim := a.dim,hr := a.count] => RationalTailScale.dimension dim hr
    have low := bound (pair.weighs size h.integral)
    exact .inr (ipra_fact [hr := a.count,hx := a.scale,low] => tail_cancel hr hx low)

#print axioms PeakTests.envelope_of_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
