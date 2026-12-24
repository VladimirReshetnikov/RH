import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumnDivision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakDetector
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceQuotientBound

/-! # A lower evaluation bound by division at a detecting place -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2150000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w I : PTm 1}
variable {g : PlaceRows} {n q r X L i j Q R c D H : PTm 1}

/-- At any place detecting v, the evaluation of w is bounded away
from zero if both w and its inverse have bounded height. -/
theorem UnitColumn.place_lower (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (cmp : PlaceComparison M x p n q (gaussianSizes (g.read p.d) Q R (c*Q) (Q*D)))
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (low : le (R * unitSize p.d p.D v) (g.size p.d i j v) ∈ theory M x)
    (eq : (Q ≐ c*R) ∈ theory M x)
    (cap : le (unitSize p.d p.D w) H ∈ theory M x)
    (inv : le (unitSize p.d p.D (unitInverse p.E p.e p.d w)) I ∈ theory M x)
    (room : le (two * D * H * I) R ∈ theory M x) :
    le Q (two * two * c * c * I * g.size p.d i j w) ∈ theory M x := by
  obtain ⟨z,link,cost⟩ := a.divide b ord inv
  have prod := cmp.product b z hi hj
  have small := cmp.small z hi hj
  simp only [PlaceRows.size_at] at prod small
  ipra_derive [hq := cmp.scale,hv := a.size_pos ord,low,eq,room,prod,
    eval := g.size_matEq i j link,small,cap,cost]
  exact PlaceQuotientBound.lower hq hv low eq room
    (le_congr (congrMul (.eqRefl Q) eval) (.eqRefl _) prod) small cap cost

#print axioms UnitColumn.place_lower

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
