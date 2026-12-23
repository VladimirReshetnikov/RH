import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicRootCap
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCeilingBand
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmTest

/-! # Logarithmic cost of a dyadic rational root bound

At mesh D the harmonic ceiling costs at most three extra units per
root. Rounding the numerator and denominator to powers of two adds
at most another 2D units per root. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dyadic_root_price (y e D : PTm n) (a : ZT n)
    (hy : Γ ⊢[PRAAx] nonzero y) (he : Γ ⊢[PRAAx] le one e) (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D a) :
    Γ ⊢[PRAAx] zle (ZT.ofNat e*harmonicCeiling (rootCapTop y e) (rootCapBottom y e) D D)
      (a+ZT.ofNat (e*(two*D+num 3))) := by
  ipra_rcases dyadic_root_cap y e hy he as ⟨ha,hb,_lo,rev⟩
  have room : Γ ⊢[PRAAx] le (two*D+D) (num 3*D) := by ipra_le 0
  have inv := power e hd (under_reverse_ceiling hd hd room ha hb)
  have slack := under_dyadic_scaled hd (pw_one_le Common.one_le_two (two*e))
    (le_refl _) (PolynomialBisection.zle_refl _)
  have cmp := under_compare hd (product hd slack cap) inv
    (le_congr (by ipra_ring) (.eqRefl _) rev)
  ipra_zle zsl cmp

#print axioms dyadic_root_price

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
