import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Header
import IPRADerivations.Core.OrderCertificates

/-! # Absorbing an endpoint and a rounding allowance with a common weight

The unweighted endpoint costs at most 16 units after clearing p.
The rounded term costs at most 10 more. A squared lower estimate
of 4 gives 32 units at the same scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Foundations.EndpointAbsorption

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem absorb (p k S P m B F l A W a d u t : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hm : Γ ⊢[PRAAx] le one m)
    (power : Γ ⊢[PRAAx] P ≐ k*S) (hP : Γ ⊢[PRAAx] le one P)
    (mesh : Γ ⊢[PRAAx] le m B) (width : Γ ⊢[PRAAx] le (p*m) a)
    (low : Γ ⊢[PRAAx] le F (num 4*l)) (room : Γ ⊢[PRAAx] le F (B*l))
    (gain : Γ ⊢[PRAAx] le (p*A) (num 4*S*a))
    (loss : Γ ⊢[PRAAx] p*W ≐ num 4*S*a*(u*u)*t)
    (logs : Γ ⊢[PRAAx] le (num 4*d) u) (boost : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] le (two*(d*d)*(k*m*A*F+(two*P*m+num 3)*(B*l+F))) (B*k*W*l) := by
  have endpoint := Common.mul_le_mul gain (Common.mul_le_mul mesh low)
  have count : Γ ⊢[PRAAx] le (two*P*m+num 3) (num 5*P*m) := by
    ipra_le 3*sl (Common.one_le_mul _ _ hP hm)
  have total : Γ ⊢[PRAAx] le (B*l+F) (two*(B*l)) := by ipra_le sl room
  have rounding := Common.mul_le_mul (mul_le_mul_left p count) total
  have used : Γ ⊢[PRAAx] le (p*(two*P*m+num 3)*(B*l+F)) (num 10*P*a*B*l) := by
    ipra_le sl rounding + 𝔞 (num 10*P*B*l)*sl width
  have paid := le_congr (.eqRefl _) (congrMul (congrMul (congrMul (congrMul
    (.eqRefl (num 10)) power) (.eqRefl a)) (.eqRefl B)) (.eqRefl l)) used
  have squared := Common.mul_le_mul (Common.mul_le_mul logs logs) boost
  have supply : Γ ⊢[PRAAx] le (num 64*S*a*d*d) (p*W) := by
    ipra_le 𝔞 (num 4*S*a)*sl squared with natEq loss
  apply Common.mul_cancel_le hp
  ipra_le 𝔞 (two*d*d*k)*sl endpoint + 𝔞 (two*d*d)*sl paid +
    𝔞 (B*k*l)*sl supply + 𝔞 (num 12*S*a*d*d*B*k*l)

#print axioms absorb

end LeanProofs.IPRA.Foundations.EndpointAbsorption
