import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationContinuity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCyclicSupport

/-! The native Fejér average of the finite even Gaussian periodization
recovers the literal seam value with explicit rational error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianPeriodizedFejer

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootComplement (complementProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianCyclicRootChord (denominator reserve subst_reserve)
open GaussianEuclideanDistanceName (fraction)
open GaussianFourierPeriodization (period periodBody period_at)
open GaussianFourierPeriodizationContinuity (period_bound period_canonical period_near_zero period_near_wrap)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bounded_difference)
open RationalArgmin (rationalLE)
open TwistThetaFejerApproximation (rowControls convolution convolution_approximation)
open TwistThetaFejerCyclicSupport (farWeightNumerator subst_farWeightNumerator cyclic_kernel_far)
open TwistThetaFejerGridMass (realKernelBody real_kernel_at)
open TwistThetaFejerNativeFar (nativeKernel)
open TwistThetaGaussParseval (gramBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def localNumerator (q c d K H : PTm n) : PTm n := K*(two*(num 16*c*K*unit q+num 14*d*H))
def localDenominator (q d H : PTm n) : PTm n := d*H*unit q
ipra_subst localNumerator
ipra_subst localDenominator

/-- The precision needed for sampled Fourier phases and both angular
separation estimates on the same grid. -/
def phaseBudget (p s P M H : PTm n) : Fm PTm n :=
  le (phasePrecisionFloor s) p ⋏ (le (reserve P) (unit s) ⋏
    (le ((two*denominator P)*(one+pw (num 3) (num 8)*two)) (unit s) ⋏
      (le ((two*denominator H)*complementProductBudget) (unit s) ⋏ le (M*cyclicProductBudget) (unit s))))
ipra_subst phaseBudget [phasePrecisionFloor, subst_reserve, denominator, GaussianCyclicRootChord.phaseDenominator,
  cyclicProductBudget, complementProductBudget, CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget]

private theorem local_radius (q c d P K H r : PTm n) (u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hP : Γ ⊢[PRAAx] le one P) (hH : Γ ⊢[PRAAx] le one H)
    (near : Γ ⊢[PRAAx] le (r*H) P)
    (observation : Γ ⊢[PRAAx] distanceBounded u v (K*(two*(num 16*c*K*r*unit q+num 14*d*P))) (d*P*unit q)) :
    Γ ⊢[PRAAx] distanceBounded u v (localNumerator q c d K H) (localDenominator q d H) := by
  have hU := unit_positive (Γ := Γ) q
  refine distance_radius_mono u v _ _ _ _ (positive_product _ _ (positive_product _ _ hd hP) hU)
    (positive_product _ _ (positive_product _ _ hd hH) hU) ?_ observation
  unfold localNumerator localDenominator
  ipra_le (32*𝔞 K*𝔞 c*𝔞 K*𝔞 d*𝔞(unit q)*𝔞(unit q))*sl near

private theorem row_alternative (p q s P M c d K H r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] le one H) (hr : Γ ⊢[PRAAx] lt r P)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H) :
    Γ ⊢[PRAAx] distanceBounded (period q c d P K r) (period q c d P K zero) (localNumerator q c d K H) (localDenominator q d H) ⋎
      rationalLE (nativeKernel p P M r) (fraction (farWeightNumerator H) M) := by
  ipra_rcases le_total (r*H) P as close | away with [hP, hM, hd, hH, hr, budget]
  · exact .orI₁ (local_radius q c d P K H r _ _ hd hP hH close (period_near_zero q c d P K r hP hd (le_of_lt hr)))
  · ipra_rcases le_total ((monus P r)*H) P as closeWrap | awayWrap with [hP, hM, hd, hH, hr, budget, away]
    · exact .orI₁ (local_radius q c d P K H (monus P r) _ _ hd hP hH closeWrap
        (period_near_wrap q c d P K r hP hd (le_of_lt hr)))
    · exact .orI₂ (cyclic_kernel_far p s P M r H zero zero hP hM hH hr away awayWrap budget.andE₁
        budget.andE₂.andE₁ budget.andE₂.andE₂.andE₁ budget.andE₂.andE₂.andE₂.andE₁ budget.andE₂.andE₂.andE₂.andE₂)

private theorem controlled_row (p q s P M c d K H r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] le one H) (hr : Γ ⊢[PRAAx] lt r P)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H) :
    let v := period q c d P K zero
    let w := inst2 periodBody r (GaussianFourierPeriodization.data q c d P K)
    Γ ⊢[PRAAx] distanceBounded w v (num 8*K) one ⋏
      (distanceBounded w v (localNumerator q c d K H) (localDenominator q d H) ⋎
        rationalLE (inst2 realKernelBody r (TwistThetaFejerGridMass.data p P M)) (fraction (farWeightNumerator H) M)) := by
  intro v w
  have rw := period_at (Γ := Γ) q c d P K r
  have globalBound := bounded_difference _ _ (num 4*K) one (num 4*K) one (le_refl one) (le_refl one)
    (period_bound (Γ := Γ) q c d P K r hP hd) (period_bound q c d P K zero hP hd)
  refine .andI (distance_congr rw.eqSymm (.eqRefl _) (by ipra_ring) (one_mul one) globalBound) ?_
  ipra_rcases row_alternative p q s P M c d K H r hP hM hd hH hr budget as localBound | far
  · exact .orI₁ (distance_congr (period_at q c d P K r).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) localBound)
  · exact .orI₂ (RationalArgmin.rationalLE_congr (real_kernel_at p P M r).eqSymm (.eqRefl _) far)

/-- The average recovers the seam value of the literal even Gaussian
periodization. The finite cutoff and the phase-grid resolution remain
independent. -/
theorem periodization_at_seam (p q s P M c d K H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d) (hH : Γ ⊢[PRAAx] le one H)
    (size : Γ ⊢[PRAAx] le M P) (clock : Γ ⊢[PRAAx] le (separationPrecision P) s)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H) :
    let U := (M*P)*unit s
    let L := (M*M)*gramBudget P
    let E := localNumerator q c d K H
    let B := localDenominator q d H
    let C := (E*(L+U))*(M*one)+(farWeightNumerator H*(num 8*K))*(B*U)
    let T := (B*U)*(M*one)
    Γ ⊢[PRAAx] distanceBounded
      (convolution periodBody p P M (GaussianFourierPeriodization.data q c d P K)) (period q c d P K zero)
      (C*(one*U)+((num 4*K)*L)*T) (T*(one*U)) := by
  intro U L E B C T
  let y := GaussianFourierPeriodization.data q c d P K
  let z := period q c d P K zero
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (positive_product _ _ hd hH) (unit_positive q)
  have controls : Γ ⊢[PRAAx] rowControls periodBody p P M y z E B (num 8*K) one (farWeightNumerator H) M := by
    ipra_enter [hi] with [hP, hM, hd, hH, budget] using [y, z, E, B, Syn.shift, subst_phaseBudget,
      GaussianFourierPeriodization.subst_data, GaussianFourierPeriodization.subst_period,
      TwistThetaFejerGridMass.subst_data, subst_localNumerator, subst_localDenominator, subst_farWeightNumerator,
      PTm.subst_mul]
    let sh (u : PTm n) := Syn.shift u
    exact controlled_row (sh p) (sh q) (sh s) (sh P) (sh M) (sh c) (sh d) (sh K) (sh H) (var 0)
      hP hM hd hH hi budget
  exact convolution_approximation periodBody p P M y z s E B (num 8*K) one (farWeightNumerator H) M (num 4*K) one
    hP hM size clock budget.andE₁ hB (le_refl one) hM (le_refl one) (period_canonical _ _ _ _ _ _)
    (period_bound q c d P K zero hP hd) controls

#print axioms periodization_at_seam

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianPeriodizedFejer
