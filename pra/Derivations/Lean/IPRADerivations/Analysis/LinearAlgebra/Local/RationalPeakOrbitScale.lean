import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceSchedule

/-! # Changing the scale of the four evaluation inequalities -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open PlaceScale (seedCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K X Y Z L G v : PTm n}

theorem OrbitScale.high (k : Γ ⊢[PRAAx] le one K) (g : Γ ⊢[PRAAx] le G K)
    (h : Γ ⊢[PRAAx] le (K * (X*Z) * (X*Y)) (G*v)) :
    Γ ⊢[PRAAx] le (X*Z*X*Y) v := by
  apply Common.mul_cancel_le k
  exact le_congr (by ipra_ring) (.eqRefl _) (le_trans h (mul_le_mul_right v g))

theorem OrbitScale.all (k : Γ ⊢[PRAAx] le one K) (g : Γ ⊢[PRAAx] le G K)
    (h : Γ ⊢[PRAAx] le (K * (X*Z)) (G*v)) : Γ ⊢[PRAAx] le (X*Z) v :=
  Common.mul_cancel_le k (le_trans h (mul_le_mul_right v g))

theorem OrbitScale.cap (l : Γ ⊢[PRAAx] le L (K * (K * (X*Z))))
    (h : Γ ⊢[PRAAx] le v (L * (X*Y))) :
    Γ ⊢[PRAAx] le v (X*Z * seedCap K X Y) := by
  unfold seedCap
  exact le_trans h (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (X*Y) l))

theorem OrbitScale.other (x : Γ ⊢[PRAAx] le one X) (l : Γ ⊢[PRAAx] le L (K * (K * (X*Z))))
    (h : Γ ⊢[PRAAx] le (X*v) L) : Γ ⊢[PRAAx] le v (K*K*Z) :=
  Common.mul_cancel_le x (le_congr (.eqRefl _) (by ipra_ring) (le_trans h l))

#print axioms OrbitScale.high
#print axioms OrbitScale.all
#print axioms OrbitScale.cap
#print axioms OrbitScale.other

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
