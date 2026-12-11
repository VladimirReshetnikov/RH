import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalGermScale
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The physical cubic-mesh threshold supplies the Sample denominator
margins needed by the exact centered quotient readback. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalGermSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate canonical qzero qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one_left)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalWeightedApartness (lower_of_near_unit)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open GaussianRationalTranslation (translated ascending_constant)
open GaussianRationalSyntheticDivision (qadd_sub_cancel)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalQuotientPerturbation (quotient)
open PrimeRemainderGermDerivative (coefficientCap)
open PrimeRemainderShiftedQuotientJet (shiftDenominator)
open PrimeRemainderPhysicalGermScale (normalizedSample sample_physical_offset meshThreshold scaledJetAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem near_unit_half (u : PTm n) (hc : Γ ⊢[PRAAx] canonical u)
    (hu : Γ ⊢[PRAAx] bounded u one two) : Γ ⊢[PRAAx] lower (qadd qone u) one (num 4) := by
  have dist : Γ ⊢[PRAAx] distanceBounded (qadd qone u) qone one two :=
    bound_congr (qadd_sub_cancel qone u hc).eqSymm (.eqRefl _) (.eqRefl _) hu
  exact lower_of_near_unit _ (distance_radius_mono _ _ one two (num 3) (num 4)
    (by ipra_pos) (by ipra_pos) (by ipra_le!) dist)

private theorem input_cap_le_germ_cap (M : PTm n) :
    Γ ⊢[PRAAx] le M (coefficientCap (M+M)) := by
  have square : Γ ⊢[PRAAx] le M (M*M) :=
    le_congr (.eqRefl _) (Common.pw_two M) (le_base_pw (a := M) (e := two) Common.one_le_two)
  ipra_le! using [coefficientCap]

/-- A paid query in the normalized chart gives margins for its unit
factor and for the physical denominator of the centered quotient. -/
theorem point_margins (Q d B u M D : PTm n)
    (lq : Γ ⊢[PRAAx] length Q ≐ succ d)
    (hQ : Γ ⊢[PRAAx] coefficientBounds Q M) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (hu : Γ ⊢[PRAAx] canonical u)
    (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (ub : Γ ⊢[PRAAx] bounded u one (shiftDenominator (coefficientCap (M+M)) (D*D))) :
    let t := qmul (radiusPoint one B) u
    Γ ⊢[PRAAx] lower (qadd qone u) one (num 4) ⋏
      lower (PrimeRemainderCenteredQuotient.shiftedDenominator t (evaluate Q u)) one (num 8*D) := by
  intro t
  let A := coefficientCap (M+M)
  let H := shiftDenominator A (D*D)
  have hD2 : Γ ⊢[PRAAx] le one (D*D) := by ipra_pos
  have tc : Γ ⊢[PRAAx] canonical t := GaussianRationalHorner.qmul_canonical _ _
  have uh : Γ ⊢[PRAAx] bounded u one two :=
    bounded_radius_mono_den (by ipra_pos) (by ipra_le! using [H, shiftDenominator]) ub
  have inv : Γ ⊢[PRAAx] bounded (radiusPoint one B) one one :=
    bounded_radius_mono_den (le_refl one) hB (radius_bounded one B hB)
  have th : Γ ⊢[PRAAx] bounded t one two :=
    bound_congr (.eqRefl t) (one_mul one) (.eqRefl _) (bounded_product_one_left (by ipra_pos) inv uh)
  have denomOrder : Γ ⊢[PRAAx] le (shiftDenominator M D) H :=
    Common.mul_le_mul (Common.mul_le_mul (le_refl (num 8)) (by ipra_le! with [mul_le_mul_left D hD]))
      (Order.succ_le_succ (input_cap_le_germ_cap M))
  have lowerQ := PrimeRemainderShiftedQuotientJet.shifted_denominator_lower Q d u M D lq hQ hD h₀ hu
    (bounded_radius_mono_den (by ipra_pos using [shiftDenominator]) denomOrder ub)
  have atSample : Γ ⊢[PRAAx] exponentCoefficient (translated Q d u) d zero ≐ evaluate Q u :=
    (exponent_inside _ _ _ (zero_le d)).eqTrans (ascending_constant Q d u)
  have qf := lower_congr atSample (.eqRefl _) (.eqRefl _) lowerQ
  have f := product_lower (qadd qone t) (evaluate Q u) one (num 4) one (two*D) (by ipra_pos)
    (by ipra_pos) (near_unit_half t tc th) qf
  exact .andI (near_unit_half u hu uh) (lower_congr (.eqRefl _) (one_mul one) (by ipra_ring) f)

/-- On the same explicit cubic-mesh threshold used for the derivative
bound, both actual scaled-value denominators have quantitative margins. -/
theorem sample_margins (Q d B a g M D : PTm n)
    (lq : Γ ⊢[PRAAx] length Q ≐ succ d)
    (hQ : Γ ⊢[PRAAx] coefficientBounds Q M) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (ht : Γ ⊢[PRAAx] le (g*meshThreshold M D B) (pw a (num 3))) :
    let u := normalizedSample B a g
    let t := radiusPoint g (pw a (num 3))
    Γ ⊢[PRAAx] lower (qadd qone u) one (num 4) ⋏
      lower (PrimeRemainderCenteredQuotient.shiftedDenominator t (evaluate Q u)) one (num 8*D) := by
  intro u t
  let A := coefficientCap (M+M)
  let H := shiftDenominator A (D*D)
  let L := pw a (num 3)
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos using [H, shiftDenominator]
  have hL : Γ ⊢[PRAAx] le one L := by ipra_pos using [L]
  have ub : Γ ⊢[PRAAx] bounded u one H :=
    bounded_radius_mono _ _ _ _ _ hL hH (by ipra_le! using [L, H, A, meshThreshold]) (radius_bounded (g*B) L hL)
  have hu : Γ ⊢[PRAAx] canonical u := GaussianRationalHorner.ofGaussian_canonical _ _ hL
  ipra_rcases point_margins Q d B u M D lq hQ hD hB hu h₀ ub as ⟨hm₁, hm₂⟩
  have shifted := GaussianRationalSyntheticDivision.qmul_congr
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl qone) (sample_physical_offset B a g hB ha))
    (.eqRefl (evaluate Q u))
  exact .andI hm₁ (lower_congr shifted (.eqRefl _) (.eqRefl _) hm₂)

/-- The numeric mesh threshold and the original center margin suffice to
recover the physical centered quotient difference from the actual computed jet. -/
theorem scaled_jet_zero_at_threshold (P Q dP dQ B a g K M D : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hQ : Γ ⊢[PRAAx] coefficientBounds Q M) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (ht : Γ ⊢[PRAAx] le (g*meshThreshold M D B) (pw a (num 3))) :
    let u := normalizedSample B a g
    let t := radiusPoint g (pw a (num 3))
    Γ ⊢[PRAAx] qmul t (scaledJetAt P Q dP dQ B u K zero) ≐
      qsub (quotient (evaluate P u) (PrimeRemainderCenteredQuotient.shiftedDenominator t (evaluate Q u)))
        (quotient (evaluate P qzero) (evaluate Q qzero)) := by
  ipra_rcases sample_margins Q dQ B a g M D lq hQ hD hB ha h₀ ht as ⟨hm₁, hm₂⟩
  exact PrimeRemainderPhysicalGermScale.scaled_jet_zero_sample_factor P Q dP dQ B a g K (num 4) (num 8*D) D
    lp lq hB ha (by ipra_pos) (by ipra_pos) hD hm₁ hm₂ h₀

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalGermSample
