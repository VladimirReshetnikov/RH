import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakTests
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakUnit

/-! # A uniform evaluation estimate for the constructed unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianL1 (norm1)
open RationalRowEvaluation (evaluate)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {n q G d r X L i j Q R J B v : PTm 1}

def peakConstant (p : OrderProgram) (J B : PTm 1) := two * unitCost p (rowCost J B) * p.d * J

/-- A unit and an estimate valid for any weight certified by the rows. -/
theorem PeakTests.column (a : PeakTests M x p g n q r X Q R J B)
    (h : PeakLayout M x g n q G p.d r X (J*Q) i j) :
    let w := peakUnit p.E p.e p.d p.D G X r
    UnitColumn M x p w ∧ ∀ {k l t}, g.weighs M x (peakMatrix G X r) p.d t k l →
      le (t * norm1 (evaluate (g.real k l) (g.imag k l) p.d w))
        (peakConstant p J B * Q * pw X (pred r)) ∈ theory M x := by
  obtain ⟨unit,cap⟩ := ImageProduct.peak_unit (a.product h)
    a.order h.integral h.nonzero h.cap a.dim a.count a.scale
  refine ⟨unit,?_⟩
  intro k l t bound
  ipra_derive [cap,small := bound unit.integral]
  unfold peakConstant
  exact le_congr (.eqRefl _) (by ipra_ring) (le_trans small (mul_le_mul_left two cap))

#print axioms PeakTests.column

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
