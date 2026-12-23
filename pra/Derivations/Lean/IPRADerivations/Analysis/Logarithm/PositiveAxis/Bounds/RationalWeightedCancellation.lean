import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCeilingBand
import IPRADerivations.Foundations.PowerTactics

/-! # A harmonic ceiling from a weighted rational product

An upper bound for (A/B)^e (U/V)^k and one for (V/U)^p suffice.
The bounds may have unrelated denominators. Only the final
harmonic ceiling of A/B incurs a rounding loss. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V D N T : PTm n} {a b : ZT n}

/-- A finite upper rate on a product with a positive exponent
already certifies that the numerator and denominator of that factor
are positive. -/
theorem weighted_positive {e k : PTm n} (he : Γ ⊢[PRAAx] le one e)
    (cap : Γ ⊢[PRAAx] under (pw A e*pw U k) (pw B e*pw V k) N a) :
    Γ ⊢[PRAAx] le one A ⋏ le one B := by
  have pos (x : PTm n) (h : Γ ⊢[PRAAx] le one (pw x e)) : Γ ⊢[PRAAx] le one x := by
    have eq := ((congrAp2 powF (eq_add_of_le he) (.eqRefl x)).eqTrans (pw_add x one _)).eqTrans
      (congrMul (pw_one x) (.eqRefl _))
    exact OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) eq h)
  exact .andI (pos A (OrderTactics.one_le_of_mul_left cap.andE₁.andE₁))
    (pos B (OrderTactics.one_le_of_mul_left cap.andE₁.andE₂))

theorem weighted_ceiling (e k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] under (pw A e*pw U k) (pw B e*pw V k) N a)
    (inv : Γ ⊢[PRAAx] under V U T b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (N*T*e)*(harmonicCeiling A B D D-ZT.ofNat (num 3)))
      (ZT.ofNat D*(ZT.ofNat T*a+ZT.ofNat (N*k)*b)) := by
  let W := D*N*T
  have hw : Γ ⊢[PRAAx] le one W := Common.one_le_mul _ _ (Common.one_le_mul _ _ hd hn) ht
  have rev := under_reverse_ceiling (K := num 3) hd hd (by ipra_le 0) ha hb
  have x := change_scale hn hw cap (b := ZT.ofNat (D*T)*a) (by unfold W; ipra_ring)
  have y := change_scale ht hw inv (b := ZT.ofNat (D*N)*b) (by unfold W; ipra_ring)
  have z := change_scale hd hw rev
    (b := ZT.ofNat (N*T)*(ZT.ofNat (num 3)-harmonicCeiling A B D D)) (by unfold W; ipra_ring)
  have cmp := under_compare hw x (product hw (power e hw z) (power k hw y)) (le_refl _)
  ipra_zle zsl cmp

/-- Raise the product to `p` before cancellation, so that the
reciprocal bound can be used without extracting a root. -/
theorem weighted_ceiling_power (e k p : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] under (pw A e*pw U k) (pw B e*pw V k) N a)
    (inv : Γ ⊢[PRAAx] under (pw V p) (pw U p) T b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (N*T*e*p)*(harmonicCeiling A B D D-ZT.ofNat (num 3)))
      (ZT.ofNat D*(ZT.ofNat (T*p)*a+ZT.ofNat (N*k)*b)) := by
  have raised : Γ ⊢[PRAAx] under (pw A (e*p)*pw (pw U p) k) (pw B (e*p)*pw (pw V p) k)
      N (ZT.ofNat p*a) :=
    under_congr hn (by ipra_pow_eq) (by ipra_pow_eq) (.eqRefl _) (ZT.derive rfl) (power p hn cap)
  ipra_zle zsl (weighted_ceiling (e*p) k hd hn ht ha hb raised inv)

#print axioms weighted_positive
#print axioms weighted_ceiling
#print axioms weighted_ceiling_power

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
