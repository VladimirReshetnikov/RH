import IPRADerivations.Analysis.Polynomials.Valuations.TropicalProduct.Family
import IPRADerivations.Analysis.Polynomials.Valuations.PrimePowerGaussSearch

/-!
# A common level for finitely many Gauss profiles

Search on the min-plus convolution of the input lists. The level
bound depends on the prime, slope, cost parameter and sum of the
initial Gauss values. It is independent of the number of lists.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.TropicalProduct

open_ipra exports
open PrimePowerGauss (denom denom_pos limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {f X : PTm 2} {p N K z r L B C : PTm n}

def level (f X : PTm 2) (N K z p C L B : PTm n) :=
  PrimePowerGauss.level list (length N K) (product f X N K z) p C L B
ipra_subst level [PrimePowerGauss.subst_level,subst_length,subst_product]

theorem level_spec (hp : Γ ⊢[PRAAx] le two p) (hN : Γ ⊢[PRAAx] le one N)
    (hC : Γ ⊢[PRAAx] le one C) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] valLE (mass f X N K z r L) (valFin B one)) :
    let h := level f X N K z p C L B
    Γ ⊢[PRAAx] le L h ⋏ lt h (limit L C B) ⋏
      lt (C*(h+two)*degree f X N K z one (denom p h)) (denom p h) := by
  let h := level f X N K z p C L B
  have a := valLE_trans (product_bounds f X K z r hL hN).andE₁.andE₁ cap
  have e := PrimePowerGauss.level_spec hp hC hL (PrimePowerGauss.cap_of_slope hp hr hL a)
  have j := (product_bounds f X K z one (denom_pos h hp) hN).andE₂
  exact .andI e.andE₁ (.andI e.andE₂.andE₁ (lt_of_le_of_lt (mul_le_mul_left _ j) e.andE₂.andE₂))

#print axioms level_spec

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.TropicalProduct
