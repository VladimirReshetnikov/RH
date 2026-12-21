import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourcePositive

/-! An integer comparison of the scaled value costs only linear
precision in the original spacing. Multiplication by the p-free
cofactor does not increase the denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (distanceBounded)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open TerminalLatticeMixed (spacing cofactor scaled charged)
open RationalSupMetric (denominatorOf)

open TerminalLatticeChart (nearInteger)
open RationalArithmetic (multiply multiply_guard)
open RationalIntegerNormalization (normalize normalize_unit_denominator)
open TerminalLatticeMixed (weightAt)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open RationalSignedCommonDenominator (integer_mul_denominator_le)

def linearGap (R : PTm n) := (one+one)*succ R
ipra_subst linearGap

theorem linear_paid (R : PTm n) (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (linearGap R) (tolerance R) := by
  refine mul_le_mul_left _ (Order.succ_le_succ ?_)
  exact le_congr (one_mul _) (by ipra_ring)
    (mul_le_mul_right R hr)

export LeanProofs.IPRA.Analysis.GaussianScaledProximity (integer_gap)

theorem linear_integer (x c j J z R D : PTm n)
    (hr : Γ ⊢[PRAAx] le (denominatorOf (charged c x j)) R)
    (hd : Γ ⊢[PRAAx] le (tolerance R) D)
    (e : Γ ⊢[PRAAx] distanceBounded (scaled J (embed (charged c x j))) z one D)
    (w : Γ ⊢[PRAAx] nearInteger z (linearGap R)) :
    Γ ⊢[PRAAx] denominatorOf (multiply (weightAt J c j) x) ≐ one := by
  have a := linear_paid _ (le_trans (RationalArgmin.denominator_positive _) hr)
  have h := Common.one_le_mul (Γ := Γ) _ _ (le_add_left one one) (Common.one_le_succ R)
  have q := TerminalLatticeMixed.closer _ _ one _ (Common.one_le_succ R)
    (distance_radius_mono_den h (le_trans a hd) e) w
  unfold scaled at q
  ipra_rw [← RationalGaussianEmbedding.embed_multiply (normalize (ZT.ofNat J) one) (charged c x j)] at q
  refine (congrSucc (congrSnd (RationalAlgebra.multiply_associative _ _ _))).eqTrans ?_
  exact integer_gap _ _ (multiply_guard _ _) (le_trans (integer_mul_denominator_le _ _ (normalize_unit_denominator _)) hr) q

#print axioms integer_gap
#print axioms linear_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
