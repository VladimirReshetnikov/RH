import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothSuffix
import IPRADerivations.Analysis.Gamma.BohrMollerup.BohrMollerupUniqueness

/-! The original two zeroth geometric rates have unequal gaps.
After division by the positive geometric mass, the negative factor
approaches the reciprocal of the exponent (1+a³) with an explicit error. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothRateFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded radius_congr radiusPoint)
open GaussianNaturalFraction (radius_add_same radius_rescale)
open GaussianRationalHorner (ofGaussian_canonical qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativeGap (S E : PTm n) : PTm n :=
  monus (pw (succ S) (succ E)) (pw S (succ E))

def negativeMassFactor (S E : PTm n) : PTm n :=
  radiusPoint (pw (succ S) E) (negativeGap S E)

private theorem gap_split (S E : PTm n) :
    Γ ⊢[PRAAx] pw (succ S) (succ E) ≐ pw S (succ E)+negativeGap S E :=
  eq_add_of_le (pw_le_pw _ (le_succ_self _))

private theorem gap_floor (S E : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ S) E) (negativeGap S E) := by
  ipra_le! with [gap_split S E, PowerGap.strict_power_gap (le_refl (succ S)) E]

private theorem gap_upper (S E : PTm n) :
    Γ ⊢[PRAAx] le (negativeGap S E) (succ E*pw (succ S) E) :=
  Order.monus_le_of_le_add (by ipra_le! with [PowerGap.power_gap (succ_eq_add_one S) (le_refl (succ S)) E])

private theorem gap_bernoulli (S E : PTm n) :
    Γ ⊢[PRAAx] le (succ E*pw S E) (negativeGap S E) := by
  have e : Γ ⊢[PRAAx] pw (succ S) (succ E) ≐ pw (S+one) (succ E) :=
    congrAp2 powF (.eqRefl (succ E)) (succ_eq_add_one S)
  ipra_le! with [BohrMollerupUniqueness.bernoulli (Γ := Γ) S one E, e, gap_split S E]

private theorem power_change (S E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le (succ S*pw (succ S) E) (succ S*pw S E+E*pw (succ S) E) := by
  let e := pred E
  have He : Γ ⊢[PRAAx] E ≐ succ e := Common.pos_of_one_le hE
  have h := mul_le_mul_right (succ S) (PowerGap.power_gap (Γ := Γ) (succ_eq_add_one S) (le_refl (succ S)) e)
  have same (B : PTm n) : Γ ⊢[PRAAx] pw B (succ e) ≐ pw B E := congrAp2 powF He.eqSymm (.eqRefl B)
  ipra_le! with [h, pw_succ (succ S) e, He, same (succ S), same S]

/-- The missing discrete derivative mass is bounded by (E/(S+1))
times its natural upper denominator. -/
private theorem scaled_defect (S E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    let U := pw (succ S) E
    let G := negativeGap S E
    let n := succ E
    let d := monus (n*U) G
    Γ ⊢[PRAAx] le (succ S*d) (n*E*U) := by
  intro U G N d
  ipra_le! with [congrMul (.eqRefl (succ S)) (eq_add_of_le (gap_upper S E)),
    mul_le_mul_left N (power_change S E hE), mul_le_mul_left (succ S) (gap_bernoulli S E)]
    using [d, N, U, G]

/-- The original negative zeroth mass after common positive
normalization is sharp to (E/(S+1)), uniformly in the scale. -/
theorem negative_mass_factor_distance (S E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] distanceBounded (negativeMassFactor S E) (radiusPoint one (succ E)) E (succ S) := by
  let U := pw (succ S) E
  let G := negativeGap S E
  let N := succ E
  let d := monus (N*U) G
  let D := N*G
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos
  have hG : Γ ⊢[PRAAx] le one G := by ipra_le! with [hU, gap_floor S E]
  have hN : Γ ⊢[PRAAx] le one N := by ipra_pos
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos
  have top : Γ ⊢[PRAAx] radiusPoint U G ≐ radiusPoint (N*U) D :=
    (radius_rescale U G N hG hN).eqSymm.eqTrans (radius_congr (mul_comm _ _) (mul_comm _ _))
  have bottom : Γ ⊢[PRAAx] radiusPoint one N ≐ radiusPoint G D :=
    (radius_rescale one N G hN hG).eqSymm.eqTrans (radius_congr (one_mul _) (.eqRefl _))
  have add : Γ ⊢[PRAAx] qadd (radiusPoint G D) (radiusPoint d D) ≐ radiusPoint (N*U) D :=
    (radius_add_same G d D hD).eqTrans (radius_congr (eq_add_of_le (gap_upper S E)).eqSymm (.eqRefl _))
  have equal : Γ ⊢[PRAAx] qsub (negativeMassFactor S E) (radiusPoint one N) ≐ radiusPoint d D :=
    (qsub_congr (top.eqTrans add.eqSymm) bottom).eqTrans
      (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD))
  have rise : Γ ⊢[PRAAx] le (N*E*U) (E*D) := by
    ipra_le! with [mul_le_mul_left (E*N) (gap_floor S E)] using [D, N, U, G]
  exact bound_congr equal.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono (radiusPoint d D) d D E (succ S) hD (by ipra_pos)
      (le_trans (le_congr (mul_comm (succ S) d) (.eqRefl _) (scaled_defect S E hE)) rise)
      (radius_bounded d D hD))

/-- The exact normalized factor is always at most one. -/
theorem negative_mass_factor_bounded (S E : PTm n) :
    Γ ⊢[PRAAx] bounded (negativeMassFactor S E) one one := by
  let U := pw (succ S) E
  let G := negativeGap S E
  have hG : Γ ⊢[PRAAx] le one G := by ipra_le! with [show Γ ⊢[PRAAx] le one U by ipra_pos, gap_floor S E]
  exact bounded_radius_mono _ _ _ _ _ hG (le_refl _) (by ipra_le! with [gap_floor S E]) (radius_bounded U G hG)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothRateFactor
