import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Foundations.SignedFloor

/-! Change a rational log scale and round the target down. Charging
one unit for the floor gives a sufficient test without division. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AlgebraTactics (zt_mul_le_cancel_nat_left)
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D W u : PTm n} {a x : ZT n}

theorem under_shifted_floor (hC : Γ ⊢[PRAAx] le one C)
    (hD : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le one W)
    (h : Γ ⊢[PRAAx] under A B C a)
    (fit : Γ ⊢[PRAAx] zle
      (ZT.ofNat W * (a*ZT.ofNat D + ZT.ofNat (C*succ u))) (ZT.ofNat C*x)) :
    Γ ⊢[PRAAx] under A B D (zfloor x W - ZT.ofNat u) := by
  apply under_scaled hC hD h
  apply zt_mul_le_cancel_nat_left hw
  have high := (zfloor_bounds x W hw).andE₂
  ipra_zle zsl fit + 𝔞 C*zsl high + 𝔞 C

theorem fits_shifted_floor (hC : Γ ⊢[PRAAx] le one C)
    (hD : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le one W)
    (h : Γ ⊢[PRAAx] under A B C a)
    (fit : Γ ⊢[PRAAx] zle
      (ZT.ofNat W * (a*ZT.ofNat D + ZT.ofNat (C*succ u))) (ZT.ofNat C*x)) :
    let t := zfloor x W - ZT.ofNat u
    Γ ⊢[PRAAx] le (A*bottom D t) (top D t*B) :=
  fits _ _ _ _ hD (under_shifted_floor hC hD hw h fit)

#print axioms under_shifted_floor
#print axioms fits_shifted_floor

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
