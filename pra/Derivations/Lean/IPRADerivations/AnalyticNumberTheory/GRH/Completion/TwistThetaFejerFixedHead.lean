import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianPeriodizedFejer

/-! A fixed short Gaussian head controls the Fejér seam approximation.
Its local variation and norm bounds are independent of the full cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerFixedHead

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianFourierPeriodization (period period_at periodBody subst_data subst_period)
open GaussianFourierPeriodizationContinuity (period_bound period_canonical)
open GaussianFourierPeriodizationTail (periodization_tail)
open GaussianRationalDistanceOrder (distance_congr distance_from_model_comparison norm_from_distance_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_difference)
open RationalArgmin (rationalLE)
open TwistThetaFejerApproximation (rowControls convolution convolution_approximation)
open TwistThetaFejerCyclicSupport (farWeightNumerator subst_farWeightNumerator)
open TwistThetaFejerGridMass (realKernelBody real_kernel_at)
open TwistThetaGaussParseval (gramBudget)
open TwistThetaGaussianPeriodizedFejer (phaseBudget subst_phaseBudget localNumerator subst_localNumerator
  localDenominator subst_localDenominator row_alternative)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def headNorm (N d : PTm n) : PTm n := num 4*N+num 16*d
ipra_subst headNorm

def nearNumerator (q c d N H : PTm n) : PTm n :=
  localNumerator q c d N H*(c*N)+num 32*d*localDenominator q d H
ipra_subst nearNumerator

def nearDenominator (q c d N H : PTm n) : PTm n := localDenominator q d H*(c*N)
ipra_subst nearDenominator

theorem long_period_bound (q c d P r N L : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le r P)
    (hour : Γ ⊢[PRAAx] le (two*c*((N+L)*(N+L))) (unit q)) :
    Γ ⊢[PRAAx] bounded (period q c d P (N+L) r) (headNorm N d) one := by
  let D := c*N
  let A := num 4*N
  let T := num 16*d
  have hD : Γ ⊢[PRAAx] le one D := positive_product (Γ := Γ) c N hc hN
  have small : Γ ⊢[PRAAx] bounded (period q c d P N r) A one := period_bound q c d P N r hP hd
  have scaled := bounded_radius_mono _ _ _ (A*D) D (le_refl _) hD (le_of_eq_add (d := zero) (by ipra_ring)) small
  have norm : Γ ⊢[PRAAx] bounded (period q c d P (N+L) r) (T+A*D) D :=
    norm_from_distance_same hD (periodization_tail q c d P r N L hP hc hd hN hr hour) scaled
  exact bounded_radius_mono _ _ _ _ _ hD (le_refl one)
    (by unfold headNorm A T; ipra_le 16*𝔞 d*sl hD) norm

/-- Extend any fixed-head near-or-far estimate to the original longer
period. This also covers a translated evaluation with b = (a+r) mod P. -/
theorem transfer_row (p q P M c d N L H r a b w : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (ha : Γ ⊢[PRAAx] le a P) (hb : Γ ⊢[PRAAx] le b P)
    (read : Γ ⊢[PRAAx] w ≐ period q c d P (N+L) b)
    (alternative : Γ ⊢[PRAAx] distanceBounded (period q c d P N b) (period q c d P N a)
      (localNumerator q c d N H) (localDenominator q d H) ⋎
      rationalLE (TwistThetaFejerNativeFar.nativeKernel p P M r) (GaussianEuclideanDistanceName.fraction (farWeightNumerator H) M))
    (hour : Γ ⊢[PRAAx] le (two*c*((N+L)*(N+L))) (unit q)) :
    let v := period q c d P (N+L) a
    Γ ⊢[PRAAx] distanceBounded w v (two*headNorm N d) one ⋏
      (distanceBounded w v (nearNumerator q c d N H) (nearDenominator q c d N H) ⋎
        rationalLE (inst2 realKernelBody r (TwistThetaFejerGridMass.data p P M)) (GaussianEuclideanDistanceName.fraction (farWeightNumerator H) M)) := by
  intro v
  let A := headNorm N d
  have rBound := long_period_bound q c d P b N L hP hc hd hN hb hour
  have zBound := long_period_bound q c d P a N L hP hc hd hN ha hour
  have globalBound := bounded_difference _ _ A one A one (le_refl one) (le_refl one) rBound zBound
  refine .andI (distance_congr read.eqSymm (.eqRefl _) (by ipra_ring) (one_mul one) globalBound) ?_
  ipra_rcases alternative as near | far with [hP, hc, hd, hN, hH, ha, hb, hour, read]
  · have first := periodization_tail q c d P b N L hP hc hd hN hb hour
    have last := periodization_tail q c d P a N L hP hc hd hN ha hour
    have hD := positive_product _ _ hc hN
    have hU := positive_product _ _ (positive_product _ _ hd hH) (unit_positive q)
    have together := distance_from_model_comparison _ _ _ _ _ hU hD first near last
    exact .orI₁ (distance_congr read.eqSymm (.eqRefl _)
      (by unfold nearNumerator localNumerator localDenominator; ipra_ring) (.eqRefl _) together)
  · exact .orI₂ (RationalArgmin.rationalLE_congr (real_kernel_at p P M r).eqSymm (.eqRefl _) far)

private theorem controlled_long_row (p q s P M c d N L H r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (hr : Γ ⊢[PRAAx] lt r P) (budget : Γ ⊢[PRAAx] phaseBudget p s P M H)
    (hour : Γ ⊢[PRAAx] le (two*c*((N+L)*(N+L))) (unit q)) :
    let v := period q c d P (N+L) zero
    let w := inst2 periodBody r (GaussianFourierPeriodization.data q c d P (N+L))
    Γ ⊢[PRAAx] distanceBounded w v (two*headNorm N d) one ⋏
      (distanceBounded w v (nearNumerator q c d N H) (nearDenominator q c d N H) ⋎
        rationalLE (inst2 realKernelBody r (TwistThetaFejerGridMass.data p P M)) (GaussianEuclideanDistanceName.fraction (farWeightNumerator H) M)) := by
  intro v w
  exact transfer_row p q P M c d N L H r zero r w hP hc hd hN hH (zero_le P) (le_of_lt hr)
    (period_at q c d P (N+L) r) (row_alternative p q s P M c d N H r hP hM hd hH hr budget) hour

/-- The literal Fejér convolution is compared to the full seam value,
while all norm and local variation estimates use the fixed head. -/
theorem periodization_seam_fixed_head (p q s P M c d N L H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le one c)
    (hd : Γ ⊢[PRAAx] le one d) (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (size : Γ ⊢[PRAAx] le M P) (clock : Γ ⊢[PRAAx] le (separationPrecision P) s)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H)
    (hour : Γ ⊢[PRAAx] le (two*c*((N+L)*(N+L))) (unit q)) :
    let U := (M*P)*unit s
    let G := (M*M)*gramBudget P
    let E := nearNumerator q c d N H
    let B := nearDenominator q c d N H
    let A := headNorm N d
    let C := (E*(G+U))*(M*one)+(farWeightNumerator H*(two*A))*(B*U)
    let T := (B*U)*(M*one)
    Γ ⊢[PRAAx] distanceBounded
      (convolution periodBody p P M (GaussianFourierPeriodization.data q c d P (N+L))) (period q c d P (N+L) zero)
      (C*(one*U)+(A*G)*T) (T*(one*U)) := by
  intro U G E B A C T
  let y := GaussianFourierPeriodization.data q c d P (N+L)
  let z := period q c d P (N+L) zero
  have den : Γ ⊢[PRAAx] le one B := positive_product _ _
    (positive_product _ _ (positive_product _ _ hd hH) (unit_positive q)) (positive_product _ _ hc hN)
  have controls : Γ ⊢[PRAAx] rowControls periodBody p P M y z E B (two*A) one (farWeightNumerator H) M := by
    ipra_enter [hi] with [hP, hM, hc, hd, hN, hH, budget, hour] using [y, z, E, B, A, Syn.shift, subst_phaseBudget,
      subst_data, subst_period, TwistThetaFejerGridMass.subst_data, subst_nearNumerator, subst_nearDenominator,
      subst_headNorm, subst_farWeightNumerator, unit, PTm.subst_mul, PTm.subst_add]
    let sh (u : PTm n) := Syn.shift u
    exact controlled_long_row (sh p) (sh q) (sh s) (sh P) (sh M) (sh c) (sh d) (sh N) (sh L) (sh H) (var 0)
      hP hM hc hd hN hH hi budget hour
  exact convolution_approximation periodBody p P M y z s E B (two*A) one (farWeightNumerator H) M A one
    hP hM size clock budget.andE₁ den (le_refl one) hM (le_refl one)
    (period_canonical _ _ _ _ _ _) (long_period_bound q c d P zero N L hP hc hd hN (zero_le P) hour) controls

#print axioms transfer_row
#print axioms periodization_seam_fixed_head

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerFixedHead
