import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakOrbitEstimate

/-! # Uniform peaks from the layout and basis tests -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PeakPlan

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {J B n q S : PTm 1}
variable {U W : PTm 2} {s : PeakPlan}

/-- The family of seeds and all five bounds are consequences of
the finite row tests. No estimate on a unit is required as input. -/
theorem PeakPlan.Ready.peaks (a : Ready M x p (n*q) J B s)
    (t : PeriodicAction M x p S n) (A : PTm 2) (dim : (p.d ≐ two*(n*q)) ∈ theory M x) :
    let g := PlaceRows.orbit U W S p.d
    let Q := s.Q (n*q) B
    let V := peakFamily p A s.X (n*q)
    let Z := s.Z (n*q) B
    g.tests M x p n q Q (J*Q) (Q*B) → g.recovers M x p n q (s.R (n*q) B) →
    (∀ j, lt j q ∈ theory M x →
      PeakLayout M x g n q (inst2 A j (var 0)) p.d (n*q) s.X (J*Q) (pred n) j) →
    SeedUnits M x p V q ∧
      PlacePeaks M x p S n q V (g.sizes p.d s.K s.X Z B) (scaledPeaks s.K s.X (s.Y (n*q)) Z s.H) := by
  intro g Q V Z tests recover layout
  have basis : PeakTests M x p g n q (n*q) s.X Q (s.R (n*q) B) J B :=
    ⟨t.source,dim,a.count,a.scale,a.denom,
      ipra_fact [bound := a.power,h := a.enough] => le_trans bound h,tests,recover⟩
  have err := ipra_fact [e := a.error,h := a.full] => le_trans e h
  have h := basis.estimate t A layout a.pos a.identity a.basis a.seed a.eq err
  refine ⟨h.units,h.peaks a.count a.eq a.separation ?_ a.gap a.tail a.left ?_ ?_ a.height⟩
  · exact ipra_fact [inv := a.inverse,room := a.enough] => le_trans inv room
  · exact ipra_fact [gk := a.whole,k := a.right] => le_trans gk k
  · exact ipra_fact [pk := a.high,k := a.right] => le_trans pk k

#print axioms PeakPlan.Ready.peaks

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
