import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCeilingBand
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicMeshes
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicRatio

/-! # Harmonic prices for products of powers

A common logarithm mesh incurs one error per factor. Rounding
the logarithm of the final power incurs a single error of three
units, independently of the exponent and the original mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open GammaEulerMesh (factorial_positive)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b D K M L : PTm n} {z : ZT n}

theorem under_harmonic_pair (u v f : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (fa : Γ ⊢[PRAAx] le (M*succ a) L) (fb : Γ ⊢[PRAAx] le (M*succ b) L)
    (count : Γ ⊢[PRAAx] f ≐ u+v) :
    let F := fact L
    let J := u*harmonicLogNumerator M a F+v*harmonicLogNumerator M b F
    Γ ⊢[PRAAx] under (pw a u*pw b v) one (M*F) (ZT.ofNat (M*J+F*f)) := by
  intro F J
  have ht := Common.one_le_mul _ _ hm (factorial_positive L)
  have rows := product ht (power u ht (under_nat_harmonic ha hm fa))
    (power v ht (under_nat_harmonic hb hm fb))
  refine under_congr ht (.eqRefl _) ((congrMul (pw_base_one u) (pw_base_one v)).eqTrans (one_mul _))
    (.eqRefl _) ?_ rows
  ipra_lc [J,F,harmonicUpper,harmonicLogNumerator] 𝔞 (fact L)*natEq count.eqSymm

theorem harmonic_ceiling_power_le (e : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one K)
    (bound : Γ ⊢[PRAAx] under a b D z) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D*(harmonicCeiling (pw a e) (pw b e) K K-ZT.ofNat (num 3)))
      (ZT.ofNat (K*e)*z) := by
  have raised := power e hd bound
  have rev := under_reverse_ceiling (K := num 3) hk hk (by ipra_le 0)
    raised.andE₁.andE₁ raised.andE₁.andE₂
  ipra_zle zsl (under_compare_scales hd hk raised rev (le_refl _))

#print axioms under_harmonic_pair
#print axioms harmonic_ceiling_power_le

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
