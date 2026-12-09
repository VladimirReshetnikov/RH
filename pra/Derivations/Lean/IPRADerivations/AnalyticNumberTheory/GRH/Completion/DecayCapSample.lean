import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapSample

/-!
# A decaying upper bound for the representative kernel sample

Notation of `KernelCapSample`: for naturals `1 ≤ b ≤ a`, `J` and `W ≥ 1` the target is
`t = (b/a)^J` (`target a b J`), `s = sample(p', a, b, J, 2W)` is the plain sample of the half
exponent `J/(2W)` at the clock `p' ≥ q` (`halfSample`), and the representative kernel sample is
`κ = |s|²` (`rep_square`). `sample_power_error` gives `|s^(2W) - t| ≤ cost/2^(p')`,
`cost = powerCost(a, b, J, 2W)`.

`KernelCapSample` bounds `κ ≤ 4` uniformly under the absolute guard `cost ≤ 2^q`. Here the guard
is **relative to the target**:

  `cost · a^J ≤ 2^q · b^J`        (the error is at most `t`),

so `|s^(2W)| ≤ 2t = 2 b^J/a^J`, and for every `m` with `2Wm ≤ J` (kernel exponent `σ = J/W ≥ 2m`)
the root bound gives the decay

  `κ = |s|² ≤ 4 (b/a)^(2m)`.

Proved here, as object derivations for free terms:

* `norm_square_bound`: `|s| ≤ A/B` gives `|s|² ≤ A²/B²` for the embedded squared norm;
* `near_relative`: `|z - t| ≤ ε/D`, `|t| ≤ A/B` and `ε B ≤ A D` give `|z| ≤ 2A/B`;
* `decay_absurd`: the cleared contradiction of the root step;
* `root_decay`: **the root of a decaying power decays**: `|s^k| ≤ 2 Y^k/X^k`, `k ≥ 2`,
  `X, Y ≥ 1` give `|s| ≤ 2Y/X` (else `|s^k| ≥ 2^k Y^k/X^k ≥ 4 Y^k/X^k`);
* `power_ratio`: `b^J (a^m)^(2W) ≤ (b^m)^(2W) a^J` for `b ≤ a`, `m · 2W ≤ J`;
* `half_sample_decay`: `|s| ≤ 2 b^m/a^m` under the relative guard and `m · 2W ≤ J`;
* `sample_decay`: **`κ ≤ (2 b^m)²/(a^m)²`** under the relative guard and `m · 2W ≤ J`.

Not proved here: nothing is assumed beyond the displayed hypotheses. The relative guard is an
explicit hypothesis (paid by a raised kernel clock in `DecayCapWindow`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (qsub qnormSq bounded distanceBounded bounded_to_cleared)
open GaussianRationalReciprocal (power power_canonical bound_congr bounded_product bounded_sum)
open GaussianRationalLowerBounds (lower lower_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open RationalGaussianEmbedding (embed)
open PrimeRemainderPositiveLaplaceRationalExponential (target powerCost sample_power_error)
open DensityUpperCap (bounded_rescale)
open KernelCapRoot (bounded_or_lower lower_power)
open KernelCapSample (halfClock halfSample rep_square half_clock_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Magnitudes -/

/-- `|s| ≤ A/B` gives `|s|² ≤ A²/B²` for the embedded squared norm. -/
theorem norm_square_bound (s A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] bounded s A B) :
    Γ ⊢[PRAAx] bounded (embed (qnormSq s)) (A*A) (B*B) :=
  bound_congr (GaussianExponentialRealPart.conjugate_product s) (.eqRefl _) (.eqRefl _)
    (bounded_product s (GaussianRationalConjugation.point s) A B A B hB hB h
      (GaussianRationalConjugation.point_bound s A B hB h))

/-- **Relative triangle inequality**: `|z - t| ≤ ε/D`, `|t| ≤ A/B` and `ε B ≤ A D` give
`|z| ≤ 2A/B`. -/
theorem near_relative (z t ε D A B : PTm n) (hz : Γ ⊢[PRAAx] canonical z) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (ht : Γ ⊢[PRAAx] bounded t A B) (hd : Γ ⊢[PRAAx] distanceBounded z t ε D)
    (hε : Γ ⊢[PRAAx] le (ε*B) (A*D)) : Γ ⊢[PRAAx] bounded z (two*A) B :=
  bounded_rescale _ _ _ _ _ (Common.one_le_mul _ _ hB hB) hB
    (bound_congr (GaussianRationalLinearProduct.add_sub_right t z hz) (.eqRefl _) (.eqRefl _)
      (bounded_sum t (qsub z t) A B A B hB hB ht (bounded_rescale _ _ _ _ _ hD hB hd hε)))
    (by ipra_le 0)

/-! ### The root step -/

/-- The cleared contradiction: `A² E ≤ B² N ≤ (2P)² E`, `4P ≤ A`, `P ≥ 1`, `E ≥ 1`. -/
theorem decay_absurd (A P B N E : PTm n) (φ : Fm PTm n) (c1 : Γ ⊢[PRAAx] le (A*A*E) (B*B*N))
    (c2 : Γ ⊢[PRAAx] le (B*B*N) ((two*P)*(two*P)*E)) (hA : Γ ⊢[PRAAx] le (two*(two*P)) A)
    (hP : Γ ⊢[PRAAx] le one P) (hE : Γ ⊢[PRAAx] le one E) : Γ ⊢[PRAAx] φ :=
  not_succ_le_self zero φ (by ipra_le sl c1+sl c2+sl hA*(𝔞 A+4*𝔞 P)*𝔞 E+12*sl hP*(𝔞 P+1)*𝔞 E+12*sl hE+11)

/-- **Root decay**: `|s^k| ≤ 2 Y^k/X^k` with `k ≥ 2` and `X, Y ≥ 1` gives `|s| ≤ 2Y/X`. -/
theorem root_decay (s k X Y : PTm n) (hk : Γ ⊢[PRAAx] le two k) (hX : Γ ⊢[PRAAx] le one X)
    (hY : Γ ⊢[PRAAx] le one Y) (h : Γ ⊢[PRAAx] bounded (power s k) (two*pw Y k) (pw X k)) :
    Γ ⊢[PRAAx] bounded s (two*Y) X := by
  ipra_cases (bounded_or_lower s (two*Y) X) as [hb, hl0] with [hk, hX, hY, h]
  · exact hb
  · let z := power s k
    have hXk : _ ⊢[PRAAx] le one (pw X k) := pw_one_le hX k
    exact decay_absurd _ (pw Y k) _ _ _ _
      (lower_to_cleared z (rawGaussian z) (rawDen z) (pw (two*Y) k) (pw X k) (raw_den_positive z)
        hXk (raw_represents z) (lower_power s (two*Y) X k hX hl0))
      (bounded_to_cleared z (rawGaussian z) (rawDen z) (two*pw Y k) (pw X k) (raw_den_positive z)
        hXk (raw_represents z) h)
      (le_congr (by ipra_ring) (pw_mul_bases two Y k).eqSymm (mul_le_mul_right (pw Y k)
        (le_congr ((pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl two))) (.eqRefl _)
          (pw_le_pw_exp Common.one_le_two hk))))
      (pw_one_le hY k) (positive_product _ _ (raw_den_positive z) (raw_den_positive z))

/-! ### The sample -/

/-- `b^J (a^m)^(2W) ≤ (b^m)^(2W) a^J` for `b ≤ a` and `m · 2W ≤ J`. -/
theorem power_ratio (a b J W m : PTm n) (hba : Γ ⊢[PRAAx] le b a) (hm : Γ ⊢[PRAAx] le (m*(two*W)) J) :
    Γ ⊢[PRAAx] le ((two*pw b J)*pw (pw a m) (two*W)) ((two*pw (pw b m) (two*W))*pw a J) := by
  have eJ : Γ ⊢[PRAAx] J ≐ m*(two*W)+monus J (m*(two*W)) := eq_add_of_le hm
  ipra_rw [eJ, pw_add b _ _, pw_add a _ _, pw_pow a m (two*W), pw_pow b m (two*W)]
  ipra_le 2*𝔞 (pw b (m*(two*W)))*𝔞 (pw a (m*(two*W)))*sl (pw_le_pw (monus J (m*(two*W))) hba)

/-- **The plain sample of the half exponent decays**: `|s| ≤ 2 b^m/a^m` under the relative guard
`cost · a^J ≤ 2^q · b^J` and `m · 2W ≤ J`. -/
theorem half_sample_decay (q a b J W m : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hba : Γ ⊢[PRAAx] le b a) (hW : Γ ⊢[PRAAx] le one W) (hm : Γ ⊢[PRAAx] le (m*(two*W)) J)
    (guard : Γ ⊢[PRAAx] le (powerCost a b J (two*W)*pw a J) (unit q*pw b J)) :
    Γ ⊢[PRAAx] bounded (halfSample q a b J W) (two*pw b m) (pw a m) :=
  have haJ : Γ ⊢[PRAAx] le one (pw a J) := pw_one_le ha J
  root_decay _ (two*W) (pw a m) (pw b m) (by ipra_le 2*sl hW) (pw_one_le ha m) (pw_one_le hb m)
    (bounded_rescale _ _ _ _ _ haJ (pw_one_le (pw_one_le ha m) _)
      (near_relative _ _ _ _ _ _ (power_canonical _ _) (unit_positive (halfClock q a b J W)) haJ
        (radius_bounded (pw b J) (pw a J) haJ)
        (sample_power_error (halfClock q a b J W) a b J (two*W) ha hb (by ipra_le 2*sl hW+1))
        (le_trans guard (le_congr (.eqRefl _) (mul_comm _ _)
          (mul_le_mul_right (pw b J) (GaussianExponentialReference.unit_monotone (half_clock_le q a b J W))))))
      (power_ratio a b J W m hba hm))

/-- **The representative kernel sample decays**: `κ ≤ (2 b^m)²/(a^m)²` under the relative guard
and `m · 2W ≤ J`. -/
theorem sample_decay (q a b J W m : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hba : Γ ⊢[PRAAx] le b a) (hW : Γ ⊢[PRAAx] le one W) (hm : Γ ⊢[PRAAx] le (m*(two*W)) J)
    (guard : Γ ⊢[PRAAx] le (powerCost a b J (two*W)*pw a J) (unit q*pw b J)) :
    Γ ⊢[PRAAx] bounded (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b J W)
      ((two*pw b m)*(two*pw b m)) (pw a m*pw a m) :=
  bound_congr (rep_square q a b J W).eqSymm (.eqRefl _) (.eqRefl _)
    (norm_square_bound _ _ _ (pw_one_le ha m) (half_sample_decay q a b J W m ha hb hba hW hm guard))

#print axioms near_relative
#print axioms root_decay
#print axioms half_sample_decay
#print axioms sample_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayCapSample
