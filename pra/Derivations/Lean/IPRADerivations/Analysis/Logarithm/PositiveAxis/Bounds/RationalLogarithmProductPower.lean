import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPowerOffset

/-! # A coefficient times a power at a common logarithmic scale

The coefficient estimate has a rounding loss t/M. Charge at most
t for this loss. The exponent S multiplies only the logarithm of
the base. A prefactor and a squared mass bound are paid once. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {A B E F M Z J V t P Q r s G H K : PTm n}

/-- Allow an additional factor (L+1)/L by reserving at least D/L
units of the logarithmic numerator. -/
theorem under_successor_factor {L D Y : PTm n}
    (hl : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one D)
    (base : Γ ⊢[PRAAx] under A B D (ZT.ofNat Y))
    (room : Γ ⊢[PRAAx] le (Y*L+D) (V*L)) :
    Γ ⊢[PRAAx] under (A*succ L) (B*L) D (ZT.ofNat V) := by
  have pos := Common.one_le_mul _ _ hd hl
  have a : Γ ⊢[PRAAx] under A B (D*L) (ZT.ofNat (Y*L)) :=
    change_scale hd pos base (by ipra_ring)
  have b : Γ ⊢[PRAAx] under (L+one) L (D*L) (ZT.ofNat D) :=
    change_scale hl pos (under_offset_ratio one hl) (by ipra_ring)
  have h : Γ ⊢[PRAAx] under (A*(L+one)) (B*L) D (ZT.ofNat V) := by
    refine under_scaled pos hd (product pos a b) ?_
    ipra_zle 𝔞 D*sl room
  exact under_congr hd (congrMul (.eqRefl _) (succ_eq_add_one L).eqSymm) (.eqRefl _)
    (.eqRefl _) (by ipra_ring) h

theorem under_coefficient_power (S : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hf : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one (E*F))
    (coeff : Γ ⊢[PRAAx] under Z one (M*F) (ZT.ofNat (M*J+F*t)))
    (base : Γ ⊢[PRAAx] under A B (E*F) (ZT.ofNat V)) :
    Γ ⊢[PRAAx] under (Z*pw A S) (pw B S) (E*F) (ZT.ofNat (E*J+S*V+(E*F)*t)) := by
  have h : Γ ⊢[PRAAx] under Z one (E*F) (ZT.ofNat (E*J+(E*F)*t)) := by
    refine under_scaled (Common.one_le_mul _ _ hm hf) hd coeff ?_
    ipra_zle 𝔞 (E*F*F*t)*sl hm
  exact under_congr hd (.eqRefl _) (one_mul _) (.eqRefl _) (by ipra_ring)
    (product hd h (power S hd base))

theorem under_weighted_power (S : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hf : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one (E*F))
    (coeff : Γ ⊢[PRAAx] under Z one (M*F) (ZT.ofNat (M*J+F*t)))
    (base : Γ ⊢[PRAAx] under A B (E*F) (ZT.ofNat V))
    (weight : Γ ⊢[PRAAx] under P Q (E*F) (ZT.ofNat (E*F*G)))
    (mass : Γ ⊢[PRAAx] under (r*r) (s*s) (E*F) (ZT.ofNat (E*F*H)))
    (room : Γ ⊢[PRAAx] le (G+t+H) K) :
    Γ ⊢[PRAAx] under (P*(Z*pw A S)*(r*r)) (Q*pw B S*(s*s)) (E*F)
      (ZT.ofNat (E*J+S*V+(E*F)*K)) := by
  have h := under_coefficient_power S hm hf hd coeff base
  refine under_weaken hd (product hd (product hd weight h) mass) ?_
  ipra_zle 𝔞 (E*F)*sl room

#print axioms under_successor_factor
#print axioms under_coefficient_power
#print axioms under_weighted_power

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
