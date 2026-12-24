import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductSum
import IPRADerivations.Core.SumTactics

/-! # Logarithms of finite products with affine upper bounds

A common multiplier factors out of the sum of prices. A fixed
allowance for each factor contributes the length times that allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.PairedSum (mixB scaleB mix_at scale_at sum_mix sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem under_affine_product (f g : PTm 2) (x y N M a D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      under (inst2 f (var 0) (Syn.shift x)) one (Syn.shift D)
        (ZT.ofNat (Syn.shift M*inst2 g (var 0) (Syn.shift y)+Syn.shift a)))) :
    Γ ⊢[PRAAx] under (ap2 (prodF f) N x) one D
      (ZT.ofNat (M*ap2 (sumF g) N y+N*a)) := by
  let z := pairT (pairT M y) a
  refine under_congr hd (.eqRefl _) (prod_one N x) (.eqRefl _) ?_
    (under_product_sum f one (ZB.ofNat (mixB (scaleB g) (var 1))) x x z N D hd ?_)
  · exact ZT.eq_of_parts
      ((sum_mix (scaleB g) (var 1) N (pairT M y) a).eqTrans
        (congrAdd (sum_scale g N M y) (sum_const_param N a)))
      (sum_zeroB N z)
  · ipra_enter [hi] with [hd] using [z, ZB.ofNat, ZB.val, SumTactics.inst2_one, SumTactics.inst2_zero]
    refine under_congr hd (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_ (h.allOpen.wk.impE hi)
    refine ZT.eq_of_parts ?_ (.eqRefl _)
    exact ((mix_at (scaleB g) (var 1) (var 0) (pairT (Syn.shift M) (Syn.shift y))
      (Syn.shift a)).eqTrans (congrAdd (scale_at g _ _ _) (.eqRefl _))).eqSymm

#print axioms under_affine_product

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
