import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.RewriteTactics

/-! # Cancelling common terms in a Gram price comparison

The main sum X has a bound involving H and a subtracted term l.
The lift contributes J. A frame estimate pays for the same H and J,
with the same subtraction. The discount δ may be spent on X. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace LeanProofs.IPRA.Analysis.GramPriceCancellation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (K V D F P S E k c m a b f G Q X H J l δ : PTm n)

/-- The scale V is common to the lift and the frame.
The allowance includes the credit G m Q on the lift. -/
def allowance :=
  K*(D*P*F*(G*m*Q+num 3*V*f*a)+V*δ)

private theorem reduce_scale (pos : Γ ⊢[PRAAx] le one (P*F))
    (power : Γ ⊢[PRAAx] P ≐ k*S)
    (est : Γ ⊢[PRAAx] le (K*(V*D*P*F)*(S*c*E*a*l+E*m*X))
      (K*(V*D*P*F)*S*c*(m*H+num 4*E*a*F)+E*S*F*allowance K V D F P m a f G Q δ)) :
    Γ ⊢[PRAAx] le (K*V*D*(P*c*E*a*l+E*m*k*X))
      (K*V*D*P*c*(m*H+num 4*E*a*F)+E*allowance K V D F P m a f G Q δ) := by
  apply Common.mul_cancel_le pos
  unfold allowance at est ⊢
  ipra_rw [power] at est
  ipra_rw [power]
  ipra_le 𝔞 k*sl est

private theorem rounding (unit : Γ ⊢[PRAAx] le one (V*P*E*f*a))
    (count : Γ ⊢[PRAAx] le c f) (width : Γ ⊢[PRAAx] le (m*b) a) :
    Γ ⊢[PRAAx] le (V*P*E*(num 4*c*a+num 3*f*a+num 5*m*f*b)+num 4)
      (V*P*E*(num 16*f*a)) := by
  ipra_le 𝔞 (V*P*E)*(𝔞 (num 4*a)*sl count + 𝔞 (num 5*f)*sl width) + 4*sl unit

theorem compare (lift frame : ZT n)
    (pos : Γ ⊢[PRAAx] le one (P*F))
    (unit : Γ ⊢[PRAAx] le one (V*P*E*f*a))
    (power : Γ ⊢[PRAAx] P ≐ k*S)
    (count : Γ ⊢[PRAAx] le c f) (width : Γ ⊢[PRAAx] le (m*b) a)
    (est : Γ ⊢[PRAAx] le (K*(V*D*P*F)*(S*c*E*a*l+E*m*X))
      (K*(V*D*P*F)*S*c*(m*H+num 4*E*a*F)+E*S*F*allowance K V D F P m a f G Q δ))
    (upper : Γ ⊢[PRAAx] zle (ZT.ofNat F*(lift+ZT.ofNat one+ZT.ofNat (P*m*one*E*G*Q)))
      (ZT.ofNat (V*(P*m*one)*k*J+F*(num 5*(P*m*one)*V*E*(f*b)+num 4))))
    (lower : Γ ⊢[PRAAx] zle (ZT.ofNat (P*K)*
      (ZT.ofNat (m*(c*H+k*J)+E*(num 16*f*a*F))-ZT.ofNat (E*a*c*l)))
      (ZT.ofNat (E*F)*(frame-ZT.ofNat one))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat K*(ZT.ofNat (V*E)*(⟨D*(k*m*X),δ⟩ : ZT n)+
      ZT.ofNat (D*F)*(lift+ZT.ofNat one))) (ZT.ofNat (D*(F*(V*E)))*(frame-ZT.ofNat one)) := by
  have red := reduce_scale K V D F P S E k c m a f G Q X H l δ pos power est
  have cost := rounding V P E c m a b f unit count width
  ipra_zle [allowance] sl red + 𝔞 (D*K)*zsl upper + 𝔞 (D*V)*zsl lower + 𝔞 (D*K*F)*sl cost

#print axioms compare

end LeanProofs.IPRA.Analysis.GramPriceCancellation
