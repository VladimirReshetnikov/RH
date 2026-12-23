import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Division
import IPRADerivations.Core.Header
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.SubstCommand

/-! # Rounding a cubic expression on two rational grids

Replace L/Z by L/Z + 1/B before taking a cube. When d bounds the
larger argument, the change is at most 3d²/B. A lower and an upper
integer rounding add at most two more units to the difference. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Foundations.CubicQuotient

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem increment (u z a : PTm n) (cap : Γ ⊢[PRAAx] le (u+z) a) :
    Γ ⊢[PRAAx] le ((u+z)*(u+z)*(u+z)) (u*u*u+num 3*z*a*a) := by
  ipra_le 𝔞 (num 3*z)*sl (Common.mul_le_mul cap cap) + 𝔞 (num 3*u*z*z+two*z*z*z)

/-- An integer strictly above A (L/Z + 1/B)³ / (mk). -/
def upper (A L Z B m k : PTm n) :=
  let U := B*L+Z
  let V := B*Z
  succ (quo (A*(U*U*U)) (m*k*(V*V*V)))

ipra_subst upper [quo,subst_ap2]

theorem gap (A L Z B m k d W β : PTm n)
    (hz : Γ ⊢[PRAAx] le one Z) (hb : Γ ⊢[PRAAx] le one B)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
    (cap : Γ ⊢[PRAAx] le (B*L+Z) (d*(B*Z)))
    (room : Γ ⊢[PRAAx] le (A*d*d) (m*W))
    (low : Γ ⊢[PRAAx] le (A*(L*L*L)) (m*k*(Z*Z*Z)*succ β)) :
    Γ ⊢[PRAAx] le (k*B*upper A L Z B m k) (k*B*(β+two)+num 3*W) := by
  let V := B*Z
  let U := B*L+Z
  let E := m*k*(V*V*V)
  have hv := Common.one_le_mul _ _ hb hz
  have he : Γ ⊢[PRAAx] le one E :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hm hk)
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ hv hv) hv)
  have rounded : Γ ⊢[PRAAx] le (E*upper A L Z B m k) (A*(U*U*U)+E) := by
    have h := Division.mul_quo_le (x := A*(U*U*U)) (Common.pos_of_one_le he)
    change _ ⊢[PRAAx] le (E*succ (quo (A*(U*U*U)) E)) _
    ipra_le sl h
  have cube := increment _ _ _ cap
  apply Common.mul_cancel_le
    (Common.one_le_mul _ _ hm (Common.one_le_mul _ _ (Common.one_le_mul _ _ hv hv) hz))
  dsimp only [E,V,U] at rounded
  ipra_le sl rounded + 𝔞 A*sl cube + 𝔞 (B*B*B)*sl low + 𝔞 (num 3*Z*(B*Z)*(B*Z))*sl room

theorem weighted_gap (k B W s β γ : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hb : Γ ⊢[PRAAx] le one B)
    (scale : Γ ⊢[PRAAx] le (num 12*s) (k*B))
    (pad : Γ ⊢[PRAAx] le (num 64*s) W)
    (h : Γ ⊢[PRAAx] le (k*B*γ) (k*B*(β+two)+num 3*W)) :
    Γ ⊢[PRAAx] le (num 32*s*γ) (num 32*s*β+num 9*W) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hk hb)
  ipra_le 𝔞 (num 32*s)*sl h + 𝔞 (num 8*W)*sl scale + 𝔞 (k*B)*sl pad

#print axioms increment
#print axioms gap
#print axioms weighted_gap

end LeanProofs.IPRA.Foundations.CubicQuotient
