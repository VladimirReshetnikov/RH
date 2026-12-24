import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaugeStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSizeProduct

/-! # Bounding the inverse of an integral unit by its coefficient height -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalColumnHeight (height height_gauge height_pos zero_of_height_zero)
open RationalGaugeMinimum (stepBound step_height)
open RationalIntegralBlocks (integer_regular)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v H : PTm 1}

theorem UnitColumn.inverse_height (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (cap : le (unitSize p.d p.D v) H ∈ theory M x) :
    le (unitSize p.d p.D (unitInverse p.E p.e p.d v))
      (factor p.d p.D * stepBound p.d H (height p.e p.d)) ∈ theory M x := by
  ipra_derive [ord,cap,iv := a.integral,hv := a.unit,live := (UnitColumn.identity ord).live ord]
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,ie,entries,hd⟩
  have nz := le_congr (.eqRefl _) hv.eqSymm (le_refl one)
  unfold unitSize at cap ⊢
  refine mul_le_mul_left _ (step_height (K := H) (height_gauge _ p.d)
    (integer_regular base iv) nz hd
    (le_refl one) ?_ ?_ ie (height_pos live) (Order.le_of_eq (Common.mul_one_right _).eqSymm))
  · intro W iw
    refine le_trans ?_ (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm
      (mul_le_mul_right (height W p.d) cap))
    exact le_congr (.eqRefl _) (by ipra_ring) (height_product field.andE₁ base entries iv iw)
  · intro Z _
    exact .orE (zero_or_succ (height Z p.d)) (.orI₁ (zero_of_height_zero Prf.hyp0))
      (.orI₂ (Common.one_le_of_pos Prf.hyp0))

#print axioms UnitColumn.inverse_height

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
