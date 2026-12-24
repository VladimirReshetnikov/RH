import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakGapBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceSizes

/-! # Numerical conditions on a rectangular family of peaks -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

/-- A bounds individual heights, B mixed products and C the inverse of
the full product. T and J govern expansion and contraction. At the
chosen scale each evaluation is at most F, at least P at its peak and
at most L elsewhere. W bounds all evaluations of the full product from
below and H bounds its height from above. -/
structure PeakSchedule where
  A : PTm 1
  B : PTm 1
  C : PTm 1
  T : PTm 1
  J : PTm 1
  P : PTm 1
  F : PTm 1
  L : PTm 1
  W : PTm 1
  H : PTm 1

/-- Sufficient inequalities for the height tests, all at a single precision. -/
structure PlaceBudget (M : PRAModel) (x : M.V) (p : OrderProgram) (f : PlaceSizes)
    (d : PeakSchedule) : Prop where
  positive : le one d.B ∈ theory M x
  gap : le (two * d.B * d.C) d.T ∈ theory M x
  max : le d.F (f.R * d.A) ∈ theory M x
  floor : le (f.U * d.T * unitSize p.d p.D p.e) d.P ∈ theory M x
  gain : le (two * f.Q * f.U * d.T + f.η * d.A) (d.P * f.R) ∈ theory M x
  mix : le (two * d.F * d.L + f.η * d.A * d.A) (f.Q * f.R * d.B) ∈ theory M x
  posW : le one d.W ∈ theory M x
  small : le (two * f.η * d.H) (d.W * f.R) ∈ theory M x
  cost : le (two * two * f.Q * f.U * unitSize p.d p.D p.e) (d.W * f.R * d.C) ∈ theory M x
  away : le (two * d.C * (two * d.L * f.U + f.η * d.A)) (f.Q * f.R) ∈ theory M x
  same : le (two * d.C * (two * d.F * f.η + f.R * f.η * d.A)) (f.Q * f.R * f.R) ∈ theory M x
  loss : le (two * d.C * (two * two * d.F * f.Q * f.U)) (f.Q * f.R * f.R * d.J) ∈ theory M x

/-- Tests on the individual cells of the orbit and on their full product. -/
structure PlacePeaks (M : PRAModel) (x : M.V) (p : OrderProgram) (S n q : PTm 1)
    (V : PTm 2) (f : PlaceSizes) (d : PeakSchedule) : Prop where
  high : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    le d.P (f.atCell i j (peakCell p S n q V i j)) ∈ theory M x
  cap : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
      le (f.atCell k l (peakCell p S n q V i j)) d.F ∈ theory M x
  other : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
      ((k ≐ i) ∈ theory M x ∧ (l ≐ j) ∈ theory M x) ∨
        le (f.atCell k l (peakCell p S n q V i j)) d.L ∈ theory M x
  whole : le (unitSize p.d p.D (orbitValue p S n q V one)) d.H ∈ theory M x
  all : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    le d.W (f.atCell i j (orbitValue p S n q V one)) ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q : PTm 1} {V : PTm 2}
variable {f : PlaceSizes} {d : PeakSchedule}

theorem PlacePeaks.separate (h : PlacePeaks M x p S n q V f d)
    {i j k l : PTm 1} (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (hk : lt k n ∈ theory M x) (hl : lt l q ∈ theory M x)
    (ne : ¬ ((i ≐ k) ∈ theory M x ∧ (j ≐ l) ∈ theory M x))
    (r s : PTm 1) (hr : lt r n ∈ theory M x) (hs : lt s q ∈ theory M x) :
    le (f.atCell r s (peakCell p S n q V i j)) d.L ∈ theory M x ∨
      le (f.atCell r s (peakCell p S n q V k l)) d.L ∈ theory M x := by
  rcases h.other i j hi hj r s hr hs with ⟨ei,ej⟩ | off
  · rcases h.other k l hk hl r s hr hs with ⟨ek,el⟩ | off
    · exact False.elim (ne ⟨ipra_fact [ei,ek] => ei.eqSymm.eqTrans ek,
        ipra_fact [ej,el] => ej.eqSymm.eqTrans el⟩)
    · exact .inr off
  · exact .inl off

#print axioms PlacePeaks.separate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
