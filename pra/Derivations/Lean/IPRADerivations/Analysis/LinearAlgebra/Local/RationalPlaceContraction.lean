import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitContraction
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceExpansion
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceContraction

/-! # Contraction by a unit concentrated at one place -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PlaceEstimates (contract_same contract_other)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q : PTm 1} {f : PlaceSizes}
variable {i j v y : PTm 1}

theorem PlaceComparison.contraction (h : PlaceComparison M x p n q f)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (a : UnitColumn M x p v) (b : UnitColumn M x p y) {A F L C J : PTm 1}
    (cap : le (unitSize p.d p.D v) A ∈ theory M x)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (low : le (f.R * unitSize p.d p.D y) (f.atCell i j y) ∈ theory M x)
    (top : le (f.atCell i j v) F ∈ theory M x)
    (other : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
      ((k ≐ i) ∈ theory M x ∧ (l ≐ j) ∈ theory M x) ∨ le (f.atCell k l v) L ∈ theory M x)
    (away : le (two * C * (two * L * f.U + f.η * A)) (f.Q * f.R) ∈ theory M x)
    (gain : le (two * C * (two * F * f.η + f.R * f.η * A)) (f.Q * f.R * f.R) ∈ theory M x)
    (loss : le (two * C * (two * two * F * f.Q * f.U)) (f.Q * f.R * f.R * J) ∈ theory M x) :
    UnitContraction M x p v y C J := by
  intro z c
  obtain ⟨k,l,hk,hl,bound⟩ := h.product_height ord a c
  have high := ipra_fact [bound,cap] => le_trans bound
    (add_le_add_left _ (mul_le_mul_right (unitSize p.d p.D z) (mul_le_mul_left f.η cap)))
  rcases other k l hk hl with ⟨ei,ej⟩ | off
  · ipra_derive [hq := h.scale,hr := h.lower,hy := b.size_pos ord,gain,loss,high,top,
      ev := f.congr v ei ej,ez := f.congr z ei ej,low,fac := h.factor_height ord c b hi hj]
    refine contract_same hq hr hy gain loss (s := f.atCell i j z) ?_ ?_
    · refine le_trans high (add_le_add_right _ ?_)
      exact le_congr (congrMul (congrMul (.eqRefl _) ev.eqSymm) ez.eqSymm) (.eqRefl _)
        (mul_le_mul_right (f.atCell i j z) (mul_le_mul_left two top))
    · refine le_trans ?_ fac
      exact le_congr ((mul_assoc _ _ _).eqSymm.eqTrans
        (congrMul (mul_comm _ _) (.eqRefl _))) (.eqRefl _)
        (mul_le_mul_left (f.atCell i j z) low)
  · ipra_derive [hq := h.scale,hr := h.lower,away,high,off,small := h.small c hk hl]
    refine le_trans (contract_other hq hr away ?_) (le_add_right _ _)
    refine le_trans high (add_le_add_right _ ?_)
    exact le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm
      (Common.mul_le_mul (mul_le_mul_left two off) small)

#print axioms PlaceComparison.contraction

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
