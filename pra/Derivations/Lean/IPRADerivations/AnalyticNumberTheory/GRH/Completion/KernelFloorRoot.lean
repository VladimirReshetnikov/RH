import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder

/-!
# Root monotonicity from below for Gaussian rationals

The lower companions of `KernelCapRoot` (`|·|` the Euclidean norm of `GaussianRationalMetric`,
`lower q A B` is `|q| ≥ A/B`):

* `point_lower`: `|s̄| ≥ A/B` from `|s| ≥ A/B`;
* `norm_square_lower`: `|s| ≥ 1/B` gives `|s s̄| = |s|² ≥ 1/B²` for the embedded squared norm;
* `near_lower`: **the reverse triangle inequality**: `|t| ≥ 1/T`, `|z - t| ≤ ε/D` and
  `4 T ε ≤ D` give `|z| ≥ 1/(2T)` (`t` canonical): else `|t| ≤ |z| + |t - z| ≤ 1/(2T) + 1/(4T)`;
* `root_floor`: **the root of a power that is not small is not small**: `|s^k| ≥ 1/R` and
  `2R ≤ Q^k` give `|s| ≥ 1/Q` (else `|s^k| ≤ 1/Q^k ≤ 1/(2R)`).

The contradictions are closed by the cleared arithmetic `floor_absurd`, `near_absurd`.

Not proved here: nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelFloorRoot

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (qsub qnormSq bounded distanceBounded bounded_to_cleared)
open GaussianRationalReciprocal (power bound_congr bounded_power bounded_sum)
open GaussianRationalLowerBounds (lower lower_congr product_lower lower_from_representation lower_to_cleared)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open RationalGaussianEmbedding (embed)
open KernelCapRoot (bounded_or_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- `|s̄| ≥ A/B` from `|s| ≥ A/B`. -/
theorem point_lower (s A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] lower s A B) :
    Γ ⊢[PRAAx] lower (GaussianRationalConjugation.point s) A B :=
  lower_from_representation _ (GaussianRationalReciprocal.conjugate (rawGaussian s)) (rawDen s) A B
    (raw_den_positive s) hB
    (GaussianRationalConjugation.point_represents s _ _ (raw_den_positive s) (raw_represents s))
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) (GaussianRationalReciprocal.norm_conjugate _).eqSymm)
      (lower_to_cleared s (rawGaussian s) (rawDen s) A B (raw_den_positive s) hB (raw_represents s) h))

/-- `|s| ≥ 1/B` gives `|s|² ≥ 1/B²`. -/
theorem norm_square_lower (s B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] lower s one B) :
    Γ ⊢[PRAAx] lower (embed (qnormSq s)) one (B*B) :=
  lower_congr (GaussianExponentialRealPart.conjugate_product s) (one_mul one) (.eqRefl _)
    (product_lower s (GaussianRationalConjugation.point s) one B one B hB hB h (point_lower s one B hB h))

/-! ### The cleared contradictions -/

/-- `Y ≤ R² N`, `Q² N ≤ Y`, `2R ≤ Q`, `1 ≤ Y` is contradictory. -/
theorem floor_absurd (Q R N Y : PTm n) (φ : Fm PTm n) (c1 : Γ ⊢[PRAAx] le (one*one*Y) (R*R*N))
    (c2 : Γ ⊢[PRAAx] le (Q*Q*N) (one*one*Y)) (hQ : Γ ⊢[PRAAx] le (two*R) Q) (hY : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] φ :=
  not_succ_le_self Y φ (by ipra_le sl c2+sl hQ*(𝔞 Q+2*𝔞 R)*𝔞 N+4*sl c1+3*sl hY+2)

/-- `Y ≤ T² N`, `(2TD)² N ≤ (D + 2Tε)² Y`, `4Tε ≤ D`, `1 ≤ Y`, `1 ≤ D` is contradictory. -/
theorem near_absurd (T D ε N Y : PTm n) (φ : Fm PTm n) (c1 : Γ ⊢[PRAAx] le (one*one*Y) (T*T*N))
    (c2 : Γ ⊢[PRAAx] le (((two*T)*D)*((two*T)*D)*N) ((one*D+ε*(two*T))*(one*D+ε*(two*T))*Y))
    (hε : Γ ⊢[PRAAx] le (two*two*T*ε) D) (hY : Γ ⊢[PRAAx] le one Y) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] φ :=
  not_succ_le_self Y φ (by ipra_le 4*sl c2+sl hε*(3*𝔞 D+2*(𝔞 D+2*𝔞 ε*𝔞 T))*𝔞 Y+16*𝔞 D*𝔞 D*sl c1+7*𝔞 D*𝔞 D*sl hY+7*sl hD*(𝔞 D+1)+6)

/-! ### Reverse triangle and roots -/

/-- **Reverse triangle**: `|t| ≥ 1/T`, `|z - t| ≤ ε/D`, `4Tε ≤ D` give `|z| ≥ 1/(2T)`. -/
theorem near_lower (z t ε D T : PTm n) (ht : Γ ⊢[PRAAx] canonical t) (hD : Γ ⊢[PRAAx] le one D)
    (hT : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] lower t one T) (hd : Γ ⊢[PRAAx] distanceBounded z t ε D)
    (hε : Γ ⊢[PRAAx] le (two*two*T*ε) D) : Γ ⊢[PRAAx] lower z one (two*T) := by
  ipra_cases (bounded_or_lower z one (two*T)) as [hb, hl'] with [ht, hD, hT, hl, hd, hε]
  · have h2T : _ ⊢[PRAAx] le one (two*T) := Common.one_le_mul _ _ Common.one_le_two hT
    exact near_absurd T D ε _ _ _
      (lower_to_cleared t (rawGaussian t) (rawDen t) one T (raw_den_positive t) hT (raw_represents t) hl)
      (bounded_to_cleared t (rawGaussian t) (rawDen t) _ _ (raw_den_positive t)
        (Common.one_le_mul _ _ h2T hD) (raw_represents t)
        (bound_congr (GaussianRationalLinearProduct.add_sub_right z t ht) (.eqRefl _) (.eqRefl _)
          (bounded_sum z (qsub t z) one (two*T) ε D h2T hD hb
            (GaussianRationalDistanceOrder.distance_symmetric z t ε D hD hd))))
      hε (positive_product _ _ (raw_den_positive t) (raw_den_positive t)) hD
  · exact hl'

/-- **Root floor**: `|s^k| ≥ 1/R` and `2R ≤ Q^k` give `|s| ≥ 1/Q`. -/
theorem root_floor (s k R Q : PTm n) (hQ1 : Γ ⊢[PRAAx] le one Q) (hR : Γ ⊢[PRAAx] le one R)
    (hl : Γ ⊢[PRAAx] lower (power s k) one R) (hQ : Γ ⊢[PRAAx] le (two*R) (pw Q k)) :
    Γ ⊢[PRAAx] lower s one Q := by
  ipra_cases (bounded_or_lower s one Q) as [hb, hl'] with [hQ1, hR, hl, hQ]
  · let z := power s k
    exact floor_absurd (pw Q k) R _ _ _
      (lower_to_cleared z (rawGaussian z) (rawDen z) one R (raw_den_positive z) hR (raw_represents z) hl)
      (le_congr (.eqRefl _) (congrMul (congrMul (pw_base_one k) (pw_base_one k)) (.eqRefl _))
        (bounded_to_cleared z (rawGaussian z) (rawDen z) (pw one k) (pw Q k) (raw_den_positive z)
          (pw_one_le hQ1 k) (raw_represents z) (bounded_power s one Q k hQ1 hb)))
      hQ (positive_product _ _ (raw_den_positive z) (raw_den_positive z))
  · exact hl'

#print axioms point_lower
#print axioms norm_square_lower
#print axioms near_lower
#print axioms root_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelFloorRoot
