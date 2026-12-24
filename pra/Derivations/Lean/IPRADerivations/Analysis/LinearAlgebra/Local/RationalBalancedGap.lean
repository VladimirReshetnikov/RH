import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedOrbitRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClassLifts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSubgroup
import IPRADerivations.Foundations.GeneratedModels.BoxPeriodGap

/-! # The class of a proper nonzero prefix has no fixed representative -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory padBox firstWeight zero_of_period_gap)
open LeanProofs.IPRA.RectangularSums (boxSum)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A B : PTm 3} {H : PTm 2}

/-- Multiplying a balanced ratio by an orbit prefix of length i
introduces a weight difference of i. A fixed ratio forces this difference
to be divisible by the period. -/
theorem OrbitGapBound.prefix_gap (b : OrbitGapBound M x p S n q V H)
    (t : PeriodicAction M x p S n)
    (wt : (firstWeight A q (var 0) ≐ one) ∈ theory M x) :
    UnitOrbitGap M x p S n (monomial V A p.E p.e p.d q zero (var 0))
      (UnitCoset M x p (BalancedOrbit M x p S n q V)) := by
  rintro i w hi a ⟨u,_,⟨C,D,ht,hp⟩,link⟩
  let F := padBox A (monus n i)
  obtain ⟨weight,prod⟩ := t.padded_prefix V (ipra_fact [hi] => le_of_lt hi) wt
  have shift : (boxSum (C+F) n q (var 0) ≐ boxSum D n q (var 0) + i) ∈ theory M x := by
    ipra_derive [ht,weight,l := box_add M x C F n q]
    exact l.eqTrans (congrAdd ht weight)
  refine zero_of_period_gap hi shift (b.fixed_weight (A := C+F) (B := D) t a ?_)
  ipra_derive [ord := t.source,hp,link,prod,l := t.orbitMonomial_add V C F q n (var 0)]
  ipra_alg_expr ord.andE₁.andE₁ with [l,hp,prod,link]
  rw [l,hp,prod,← link]
  ring

#print axioms OrbitGapBound.prefix_gap

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
