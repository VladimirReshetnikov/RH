import IPRADerivations.Foundations.SignedNetBudget
import IPRADerivations.Core.IntegerBounds

/-! # The one-dimensional signed net as a natural inequality

The clearing is the product of S and H, and the residual is
m H X − Y. A negative archimedean charge of two loss units adds
to the seven units in the original per-copy allowance. The two
inequalities have the same slack, even when the residual is negative. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Foundations.SignedNetBudget

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}
  (E F D m c J a p S H ℓ U X Y : PTm n)

def unitNet :=
  le (E*D*H*(m*X+S*a*c*p))
    (D*S*H*m*c*J + E*D*Y + E*S*H*F*(num 4*ℓ+num 9*U))

theorem unit_net_iff {W : ZT n}
    (eq : Γ ⊢[PRAAx] ZT.eq W (ZT.ofNat (m*H*X) - ZT.ofNat Y)) :
    (Γ ⊢[PRAAx] originalNet E F D m c J a p (S*(one*H)) one one ℓ U
      (-ZT.ofNat (two*U)) W) ↔
    (Γ ⊢[PRAAx] unitNet E F D m c J a p S H ℓ U X Y) := by
  unfold originalNet perCopy unitNet
  constructor
  · intro h
    apply ZT.le_of_ofNat_le
    ipra_zle zsl h with 𝔞 (E*D)*ZT.toZ_eq eq
  · intro h
    ipra_zle sl h with -𝔞 (E*D)*ZT.toZ_eq eq

theorem unit_net_of_upper {A B : PTm n}
    (high : Γ ⊢[PRAAx] le X A) (low : Γ ⊢[PRAAx] le B Y)
    (paid : Γ ⊢[PRAAx] unitNet E F D m c J a p S H ℓ U A B) :
    Γ ⊢[PRAAx] unitNet E F D m c J a p S H ℓ U X Y := by
  unfold unitNet at paid ⊢
  ipra_le sl paid + 𝔞 (E*D*H*m)*sl high + 𝔞 (E*D)*sl low

/-- If the subtracted row covers 64 units, spend four on the class
estimate and keep the other sixty in the observation budget. -/
theorem unit_net_of_class_upper
    (low : Γ ⊢[PRAAx] le (S*H*(num 64*a*c*F)) Y)
    (high : Γ ⊢[PRAAx] le (D*one*(S*c*E*a*p+E*m*X))
      (D*one*S*c*(m*J+num 4*E*a*F)+E*S*F*(num 4*ℓ+num 9*U+num 60*D*a*c))) :
    Γ ⊢[PRAAx] unitNet E F D m c J a p S H ℓ U X Y := by
  unfold unitNet
  ipra_le 𝔞 H*sl high + 𝔞 (E*D)*sl low

#print axioms unit_net_iff
#print axioms unit_net_of_upper
#print axioms unit_net_of_class_upper

end LeanProofs.IPRA.Foundations.SignedNetBudget
