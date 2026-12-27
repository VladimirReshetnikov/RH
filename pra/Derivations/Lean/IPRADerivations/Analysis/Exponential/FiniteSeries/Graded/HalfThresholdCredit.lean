import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.NetThreshold
import IPRADerivations.Foundations.SignedCeilingRow

/-! # Cancelling a repeated component before bounding a rounded row

A half threshold computed from A+B incurs at most one unit of rounding.
Subtracting the B component before estimating keeps the whole loss Y.
The second rounding comes from choosing the least integer entry of a row. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (leastRow zceil_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem half_threshold_credit {L H F G Y A : PTm n} {T B : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (split : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat G) (ZT.ofNat A+B))
    (paid : Γ ⊢[PRAAx] ZT.eq T (ZT.ofNat L*halfThreshold L H F G Y)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*(ZT.ofNat (two*F)*T-ZT.ofNat L*B)+ZT.ofNat (succ Y))
      (ZT.ofNat (two*L*H*(A+two*F))) := by
  have h := Common.one_le_mul _ _ (Common.one_le_two_mul L hL) hH
  have b := zceil_bounds (ZT.ofNat (two*L*H*G) - ZT.ofNat Y) (two*L*H*(two*F))
    (Common.one_le_mul _ _ h (Common.one_le_two_mul F hF))
  unfold halfThreshold at paid
  ipra_zle zsl b.andE₂ with -𝔞 (two*L*H)*ZT.toZ_eq split - 𝔞 (two*H*(two*F))*ZT.toZ_eq paid

/-- When the same component also occurs in the row credit, it drops out
of the upper bound. The nonnegative deductions E and C may be discarded. -/
theorem repeated_half_credit {L H F G Y A D P : PTm n} (k e i E C : PTm n) (s : ZT n) {T U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] P ≐ k*F)
    (split : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat G) (ZT.ofNat A+ZT.ofNat k*U))
    (paid : Γ ⊢[PRAAx] ZT.eq T (ZT.ofNat L*halfThreshold L H F G Y)) :
    let X := ZT.ofNat two*(ZT.ofNat (e*L*P*one)*T) - ZT.ofNat two*ZT.ofNat (e*L*i)
    let B := ZT.ofNat L*(s+ZT.ofNat (one*k*(e*L*k))*U)
    let o := leastRow D (L*P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*(ZT.ofNat P*(o-ZT.ofNat one)+ZT.ofNat (two*e*i)+s)+
      ZT.ofNat (e*k*succ Y)) (ZT.ofNat (two*H*e*k*L*(A+two*F))) := by
  intro X B o
  have cost := half_threshold_credit hL hH hF split paid
  have h := zceil_bounds (ZT.ofNat D*(X-B-ZT.ofNat E)-ZT.ofNat C) (D*(L*P))
    (Common.one_le_mul _ _ hD (Common.one_le_mul _ _ hL hP))
  apply IntOrder.zle_scale_cancel (Common.one_le_mul _ _ hD hL)
  ipra_zle [o,leastRow,X,B]
    𝔞 (two*H)*(zsl h.andE₂ + 𝔞 (D*E+C+one)) + 𝔞 (D*e*L*k)*zsl cost
    with -𝔞 (two*H*D*two*e*L)*ZT.toZ Γ T*natEq hp

#print axioms half_threshold_credit
#print axioms repeated_half_credit

end LeanProofs.IPRA.Analysis.GradedExponential
