import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ShiftPrice

/-! Reserve part of a quotient for an additional factor in a valuation bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem combined_bound (V D I t c W w : PTm n)
    (cost : Γ ⊢[PRAAx] le (V * D * t) (I * c))
    (charge : Γ ⊢[PRAAx] le W w) :
    Γ ⊢[PRAAx] le (V * D * (t + W)) (I * c + V * D * w) :=
  le_congr (mul_add _ _ _).eqSymm (.eqRefl _) (Common.add_le_add cost (mul_le_mul_left _ charge))

theorem reserve (p J D I d w t c q W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (cost : Γ ⊢[PRAAx] le (pw p J * D * t) (I * c))
    (charge : Γ ⊢[PRAAx] le W w) (room : Γ ⊢[PRAAx] le (D * q) d) :
    Γ ⊢[PRAAx] le (t+W+q) (shiftPrice p J D I d w c) := by
  have pos := Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) J) hd
  refine le_congr (a := q + t + W) (by ipra_ring) (.eqRefl _) (Common.add_le_add ?_ charge)
  apply Division.le_quo_of_mul_le (Common.pos_of_one_le pos)
  have h := Common.add_le_add (mul_le_mul_left (pw p J) room) cost
  exact le_congr (by ipra_ring) (.eqRefl _) h

theorem reserve_value (p J D I d w t c z W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (cost : Γ ⊢[PRAAx] le (pw p J * D * t) (I * c))
    (charge : Γ ⊢[PRAAx] le W w)
    (ord : Γ ⊢[PRAAx] ZT.eq (ν p z) (ZT.ofNat (t+W))) :
    Γ ⊢[PRAAx] zle (ν p z + ZT.ofNat (quo d D)) (ZT.ofNat (shiftPrice p J D I d w c)) := by
  have h := reserve p J D I d w t c (quo d D) W hp hd cost charge
    (Division.mul_quo_le (Common.pos_of_one_le hd))
  ipra_zle sl h with -ZT.toZ_eq ord

theorem use_reserve (p z u q i y : PTm n)
    (h : Γ ⊢[PRAAx] zle (ν p z + ZT.ofNat q) (ZT.ofNat u))
    (pay : Γ ⊢[PRAAx] zle (ZT.ofNat i) (ZT.ofNat q + ν p y)) :
    Γ ⊢[PRAAx] zle (ν p z + ZT.ofNat i) (ZT.ofNat u + ν p y) := by
  ipra_zle zsl h + zsl pay

#print axioms combined_bound
#print axioms reserve
#print axioms reserve_value
#print axioms use_reserve

end LeanProofs.IPRA.Analysis.GradedExponential
