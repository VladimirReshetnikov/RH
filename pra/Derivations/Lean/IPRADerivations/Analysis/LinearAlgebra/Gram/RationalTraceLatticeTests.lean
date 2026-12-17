import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceModelSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedChecks

/-! # Weighted frame tests on the integral plane lattice

The frame program chooses the integral metric. The chart equation
supplies symmetry of its trace form, even for a rational chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralPlane (lattice lattice_data)
open RationalMetricGraph (trace_symmetric scale_symmetric)
open RationalMetricGraph.Coordinates (chart_symmetric)
open RationalStarAlgebraTraceForm (basisTraceGram_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {c : TraceLift.Corrections n} {s : FrameInput n}
variable {U O u N f : PTm n}

def latticeTests (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (s : FrameInput n) (U O u N f : PTm n) :=
  p.linear z u (two*f) ⋏ p.frameGeometry z s.columns u s.width N (two*f) ⋏
    p.liftGeometry l x c z s U O u N f

theorem weighted_of_lattice (metric : z.metric = lattice N p.g z.blocks (two*f))
    (field : Γ ⊢[PRAAx] p.fieldData (two*f)) (pos : Γ ⊢[PRAAx] le one p.g)
    (ok : Γ ⊢[PRAAx] p.latticeTests l x c z s U O u N f) :
    Γ ⊢[PRAAx] p.weightedTests l x c z s U O u N f := by
  unfold latticeTests at ok
  ipra_rcases ok as ⟨lin,geo,lift⟩
  have star := field.andE₂.andE₁
  have T := basisTraceGram_symmetric p.E p.a p.C (two*f) star
  have sym := chart_symmetric (trace_symmetric p.g T) (scale_symmetric _ T) geo.andE₂.andE₁
  have data := lattice_data N star.andE₁.andE₁ pos lin.andE₁
  rw [← metric] at data
  exact .andI (.andI lin (.andI data.andE₁ (.andI data.andE₂.andE₁
    (.andI data.andE₂.andE₂ (.andI sym geo))))) lift

#print axioms weighted_of_lattice

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
