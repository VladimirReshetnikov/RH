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
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativeGap (S E : PTm n) : PTm n :=
  monus (pw (succ S) (succ E)) (pw S (succ E))

def negativeMassFactor (S E : PTm n) : PTm n :=
  radiusPoint (pw (succ S) E) (negativeGap S E)

private theorem gap_split (S E : PTm n) :
    Γ ⊢[PRAAx] pw (succ S) (succ E) ≐ pw S (succ E)+negativeGap S E :=
  eq_add_of_le (pw_le_pw _ (le_succ_self _))

private theorem gap_floor (S E : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ S) E) (negativeGap S E) :=
  le_of_add_le_add_right (c := pw S (succ E))
    (le_congr (add_comm _ _) ((gap_split S E).eqTrans (add_comm _ _))
      (PowerGap.strict_power_gap (le_refl (succ S)) E))

private theorem gap_upper (S E : PTm n) :
    Γ ⊢[PRAAx] le (negativeGap S E) (succ E*pw (succ S) E) := by
  have e : Γ ⊢[PRAAx] succ S ≐ S+one := succ_eq_add_one S
  exact Order.monus_le_of_le_add
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (one_mul _))
      (PowerGap.power_gap e (le_refl (succ S)) E))

private theorem gap_bernoulli (S E : PTm n) :
    Γ ⊢[PRAAx] le (succ E*pw S E) (negativeGap S E) := by
  have h := BohrMollerupUniqueness.bernoulli (Γ := Γ) S one E
  have e : Γ ⊢[PRAAx] pw (succ S) (succ E) ≐ pw (S+one) (succ E) :=
    congrAp2 powF (.eqRefl (succ E)) (succ_eq_add_one S)
  exact le_of_add_le_add_right (c := pw S (succ E))
    (le_congr ((congrAdd (.eqRefl _) (congrMul (Common.mul_one_right _) (.eqRefl _))).eqTrans
      (add_comm _ _)) (e.eqSymm.eqTrans ((gap_split S E).eqTrans (add_comm _ _))) h)

private theorem power_change (S E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le (succ S*pw (succ S) E) (succ S*pw S E+E*pw (succ S) E) := by
  let e := pred E
  have He : Γ ⊢[PRAAx] E ≐ succ e := Common.pos_of_one_le hE
  have h := PowerGap.power_gap (Γ := Γ) (succ_eq_add_one S) (le_refl (succ S)) e
  have U : Γ ⊢[PRAAx] pw (succ S) (succ e) ≐ succ S*pw (succ S) e :=
    (pw_succ _ _).eqTrans (mul_comm _ _)
  have left : Γ ⊢[PRAAx] pw (succ S) (succ e)*succ S ≐ succ S*pw (succ S) (succ e) := mul_comm _ _
  have right : Γ ⊢[PRAAx] (pw S (succ e)+one*(succ e*pw (succ S) e))*succ S ≐
      succ S*pw S (succ e)+succ e*pw (succ S) (succ e) := by
    exact (by ipra_ring : Γ ⊢[PRAAx] (pw S (succ e)+one*(succ e*pw (succ S) e))*succ S ≐
      succ S*pw S (succ e)+succ e*(succ S*pw (succ S) e)).eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl _) U.eqSymm))
  have moved := le_congr left right (mul_le_mul_right (succ S) h)
  have same (B : PTm n) : Γ ⊢[PRAAx] pw B (succ e) ≐ pw B E :=
    congrAp2 powF He.eqSymm (.eqRefl B)
  exact le_congr (congrMul (.eqRefl _) (same (succ S)))
    (congrAdd (congrMul (.eqRefl _) (same S)) (congrMul He.eqSymm (same (succ S)))) moved

/-- The missing discrete derivative mass is bounded by (E/(S+1))
times its natural upper denominator. -/
private theorem scaled_defect (S E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    let U := pw (succ S) E
    let G := negativeGap S E
    let n := succ E
    let d := monus (n*U) G
    Γ ⊢[PRAAx] le (succ S*d) (n*E*U) := by
  intro U G N d
  let V := pw S E
  let H := succ S
  have split : Γ ⊢[PRAAx] N*U ≐ G+d := eq_add_of_le (gap_upper S E)
  have factor : Γ ⊢[PRAAx] le (N*(H*U)) (N*(H*V+E*U)) := mul_le_mul_left N (power_change S E hE)
  have base : Γ ⊢[PRAAx] le (H*(N*V)+N*E*U) (H*G+N*E*U) :=
    add_le_add_right (N*E*U) (mul_le_mul_left H (gap_bernoulli S E))
  have combine : Γ ⊢[PRAAx] le (H*(N*U)) (H*G+N*E*U) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) factor) base
  apply le_of_add_le_add_right (c := H*G)
  exact le_congr ((congrMul (.eqRefl _) split).eqTrans (by dsimp only [H]; ipra_ring)) (add_comm _ _) combine

/-- The original negative zeroth mass after common positive
normalization is sharp to (E/(S+1)), uniformly in the scale. -/
theorem negative_mass_factor_distance (S E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] distanceBounded (negativeMassFactor S E) (radiusPoint one (succ E)) E (succ S) := by
  let U := pw (succ S) E
  let G := negativeGap S E
  let N := succ E
  let d := monus (N*U) G
  let D := N*G
  have hU : Γ ⊢[PRAAx] le one U := pw_one_le (Common.one_le_succ S) E
  have hG : Γ ⊢[PRAAx] le one G := le_trans hU (gap_floor S E)
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ E
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hN hG
  have top : Γ ⊢[PRAAx] radiusPoint U G ≐ radiusPoint (N*U) D :=
    (radius_rescale U G N hG hN).eqSymm.eqTrans (radius_congr (mul_comm _ _) (mul_comm _ _))
  have bottom : Γ ⊢[PRAAx] radiusPoint one N ≐ radiusPoint G D :=
    (radius_rescale one N G hN hG).eqSymm.eqTrans (radius_congr (one_mul _) (.eqRefl _))
  have add : Γ ⊢[PRAAx] qadd (radiusPoint G D) (radiusPoint d D) ≐ radiusPoint (N*U) D :=
    (radius_add_same G d D hD).eqTrans (radius_congr (eq_add_of_le (gap_upper S E)).eqSymm (.eqRefl _))
  have equal : Γ ⊢[PRAAx] qsub (negativeMassFactor S E) (radiusPoint one N) ≐ radiusPoint d D :=
    (qsub_congr (top.eqTrans add.eqSymm) bottom).eqTrans
      (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD))
  have rise : Γ ⊢[PRAAx] le (N*E*U) (E*D) :=
    le_congr (by ipra_ring) (by dsimp only [D]; ipra_ring)
      (mul_le_mul_left (E*N) (gap_floor S E))
  exact bound_congr equal.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hD (Common.one_le_succ S) (le_trans (le_congr (mul_comm (succ S) d) (.eqRefl _) (scaled_defect S E hE)) rise)
      (radius_bounded d D hD))

/-- The exact normalized factor is always at most one. -/
theorem negative_mass_factor_bounded (S E : PTm n) :
    Γ ⊢[PRAAx] bounded (negativeMassFactor S E) one one := by
  let U := pw (succ S) E
  let G := negativeGap S E
  have hG : Γ ⊢[PRAAx] le one G := le_trans (pw_one_le (Common.one_le_succ S) E) (gap_floor S E)
  exact bounded_radius_mono _ _ _ _ _ hG (le_refl _)
    (le_congr (Common.mul_one_right U).eqSymm (one_mul G).eqSymm (gap_floor S E)) (radius_bounded U G hG)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothRateFactor
