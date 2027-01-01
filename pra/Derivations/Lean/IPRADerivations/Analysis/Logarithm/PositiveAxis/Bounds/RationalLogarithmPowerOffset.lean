import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Core.IntegerBounds

/-! # Logarithmic bounds for powers with a nonnegative rounding error

The rectangle bound log((L+c)/L) ≤ c/L controls any power of
the ratio. For H ≥ 1 it also controls rounding H^J up by c/L,
since H^J + c/L ≤ H^J (1 + c/L). -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra exports
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedPositiveExponentialOrder (realOrder subst_realOrder)
open GaussianPositiveRationalLogarithm (data logF)
open GaussianStirlingMultiplicativeBoundsLog (logarithm_rectangles)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H L D : PTm n} {b : ZT n}

theorem under_offset_ratio (c : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] under (L+c) L L (ZT.ofNat c) := by
  refine .andI (.andI (le_trans hL (le_add_right _ _)) hL) ?_
  change Γ ⊢[PRAAx] realOrder logF constantF (data (L+c) L)
    (embed (GaussianEuclideanDistanceName.fraction c L))
  ipra_rw [GaussianNaturalFraction.fraction_embedding c L hL] using [subst_realOrder]
  exact (logarithm_rectangles L c hL).andE₂

theorem under_offset_power (c e : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] under (pw (L+c) e) (pw L e) L (ZT.ofNat (e*c)) :=
  under_congr hL (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (power e hL (under_offset_ratio c hL))

theorem under_unit_ratio_power (e : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] under (pw (L+one) e) (pw L e) L (ZT.ofNat e) :=
  under_congr hL (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (under_offset_power one e hL)

/-- The unrounded base can have any certified logarithmic bound. -/
theorem under_power_offset (J c : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (base : Γ ⊢[PRAAx] under H one L b) :
    Γ ⊢[PRAAx] under (pw H J*L+c) L L (ZT.ofNat J*b + ZT.ofNat c) := by
  have p := power J hL base
  have hx := p.andE₁.andE₁
  have pos := Common.one_le_mul _ _ hx hL
  refine under_mono (.andI (le_trans pos (le_add_right _ _)) hL)
    (product hL p (under_offset_ratio c hL)) ?_
  ipra_rw [pw_base_one J]
  ipra_le 𝔞 (c*L)*sl hx

theorem under_pred (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] under H one one (ZT.ofNat (pred H)) := by
  have e : Γ ⊢[PRAAx] one+pred H ≐ H :=
    (show Γ ⊢[PRAAx] one+pred H ≐ succ (pred H) by ipra_ring).eqTrans
      (Common.pos_of_one_le hH).eqSymm
  exact under_congr (le_refl one) e (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (under_offset_ratio (pred H) (le_refl one))

/-- The integral logarithmic bound J·(H−1) incurs an extra c/L. -/
theorem under_power_offset_fine (J c : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] under (pw H J*L+c) L L (ZT.ofNat (L*(pred H*J)+c)) := by
  have base : Γ ⊢[PRAAx] under H one L (ZT.ofNat (L*pred H)) :=
    change_scale (le_refl one) hL (under_pred hH) (by ipra_ring)
  exact under_congr hL (.eqRefl _) (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (under_power_offset J c hL base)

/-- Rounding up by one unit at scale L costs at most one, at any output scale D. -/
theorem under_power_offset_square (J : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under ((pw H J*L+one)*(pw H J*L+one)) (L*L) D
      (ZT.ofNat (D * (two * (H*J+one)))) := by
  have hp := le_of_lt (Common.pred_lt (Common.pos_of_one_le hH))
  have room : Γ ⊢[PRAAx] le (L*(pred H*J)+one) (L*(H*J+one)) := by
    ipra_le 𝔞 (L*J)*sl hp + sl hL
  have paid := under_weaken hL (under_power_offset_fine J one hH hL) (ZT.ofNat_le room)
  exact change_scale hL hD (product hL paid paid) (by ipra_ring)

theorem under_unit_offset_square (J k : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under ((pw H J*unit k+one)*(pw H J*unit k+one)) (unit k*unit k) D
      (ZT.ofNat (D * (two * (H*J+one)))) :=
  under_power_offset_square J hH (unit_positive k) hD

#print axioms under_offset_ratio
#print axioms under_offset_power
#print axioms under_unit_ratio_power
#print axioms under_power_offset
#print axioms under_pred
#print axioms under_power_offset_fine
#print axioms under_power_offset_square
#print axioms under_unit_offset_square

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
