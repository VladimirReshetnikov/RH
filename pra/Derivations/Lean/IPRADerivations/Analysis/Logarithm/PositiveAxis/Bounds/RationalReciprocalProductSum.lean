import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductSum
import IPRADerivations.Core.SumTactics

/-! # Summing lower bounds for logarithms of positive factors

Bounding the logarithms of the reciprocals by nonpositive prices
preserves the entire sum through a finite product. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem under_reciprocal_product (f g : PTm 2) (x y N D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      under one (inst2 f (var 0) (Syn.shift x)) (Syn.shift D)
        (-ZT.ofNat (inst2 g (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] under one (ap2 (prodF f) N x) D (-ZT.ofNat (ap2 (sumF g) N y)) := by
  refine under_congr hd (prod_one N x) (.eqRefl _) (.eqRefl _)
    ?_
    (under_product_sum one f ⟨zero,g⟩ x x y N D hd ?_)
  · exact ZT.eq_of_parts (sum_zeroB N y) (.eqRefl _)
  ipra_enter [hi] using [ZB.val,SumTactics.inst2_one,SumTactics.inst2_zero]
  exact h.allOpen.wk.impE hi

#print axioms under_reciprocal_product

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
