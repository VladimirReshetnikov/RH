import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalCeilingReciprocal
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCeilingBand
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair

/-! # A rational factor meeting a weighted logarithm budget

Choose a reciprocal exponential ceiling at scale K·E. This accounts
for the E-th power without extracting a rational root. The reverse
bound loses three units for the harmonic ceiling and one for the
exponential ceiling. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open RationalEnergyComparison (absolute_cross)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E K U V : PTm n}

def weightedWitness (E K U V : PTm n) (β : ZT n) :=
  let a := harmonicCeiling U V K K - β
  normalize (ZT.ofNat (bottom (K*E) a)) (top (K*E) a)

ipra_subst weightedWitness [subst_normalize,ZT.subst_ofNat,subst_bottom,subst_top,
  ZT.subst_sub,subst_harmonicCeiling]

private theorem weighted_bounds (β : ZT n) {A B : PTm n}
    (he : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] le one U) (hv : Γ ⊢[PRAAx] le one V)
    (lo : Γ ⊢[PRAAx] under A B (K*E) (-(harmonicCeiling U V K K - β)))
    (hi : Γ ⊢[PRAAx] under B A (K*E) (harmonicCeiling U V K K - β + ZT.ofNat one)) :
    Γ ⊢[PRAAx] under (pw A E*U) (pw B E*V) K β ⋏
      under (pw B E*V) (pw A E*U) K (ZT.ofNat (num 4)-β) := by
  have hd := Common.one_le_mul _ _ hk he
  have lift {a b : PTm n} {c : ZT n} (h : Γ ⊢[PRAAx] under a b (K*E) c) :
      Γ ⊢[PRAAx] under (pw a E) (pw b E) K c :=
    change_scale hd hk (power E hd h) (by ipra_ring)
  have topCost := under_harmonic_ceiling hk hk hu hv
  have revCost := under_reverse_ceiling (K := num 3) hk hk (by ipra_le 0) hu hv
  exact .andI (under_weaken hk (product hk (lift lo) topCost) (by ipra_zle 0))
    (under_weaken hk (product hk (lift hi) revCost) (by ipra_zle 0))

theorem weighted_witness (β : ZT n)
    (he : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] le one U) (hv : Γ ⊢[PRAAx] le one V) :
    let a := harmonicCeiling U V K K - β
    let A := bottom (K*E) a
    let B := top (K*E) a
    Γ ⊢[PRAAx] under (pw A E*U) (pw B E*V) K β ⋏
      under (pw B E*V) (pw A E*U) K (ZT.ofNat (num 4)-β) := by
  intro a A B
  have hd := Common.one_le_mul _ _ hk he
  exact weighted_bounds β he hk hu hv (under_ceiling_reciprocal _ a hd) (paid _ a hd)

theorem weighted_witness_code (β : ZT n)
    (he : Γ ⊢[PRAAx] le one E) (hk : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] le one U) (hv : Γ ⊢[PRAAx] le one V) :
    let y := weightedWitness E K U V β
    let A := zabs (numeratorOf y)
    let B := denominatorOf y
    Γ ⊢[PRAAx] under (pw A E*U) (pw B E*V) K β ⋏
      under (pw B E*V) (pw A E*U) K (ZT.ofNat (num 4)-β) := by
  intro y A B
  let a := harmonicCeiling U V K K - β
  have hd := Common.one_le_mul _ _ hk he
  have raw := under_ceiling_reciprocal (K*E) a hd
  have lo := under_normalize raw
  have eq := (absolute_cross (normalize_preserves_value (ZT.ofNat (bottom (K*E) a)) _
    raw.andE₁.andE₂)).eqTrans (congrMul (.eqRefl _) (zabs_ofNat _))
  apply weighted_bounds β he hk hu hv lo
  exact under_mono (.andI lo.andE₁.andE₂ lo.andE₁.andE₁) (paid _ a hd)
    (le_congr eq (mul_comm _ _) (le_refl _))

#print axioms subst_weightedWitness
#print axioms weighted_witness
#print axioms weighted_witness_code

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
