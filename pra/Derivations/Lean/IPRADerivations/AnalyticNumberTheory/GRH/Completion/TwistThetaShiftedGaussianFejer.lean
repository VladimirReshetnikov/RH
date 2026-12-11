import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierCyclicPeriodizationIncrement
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalCyclicShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianPeriodizedFejer

/-! The native Fejér kernel recovers an arbitrary residue value of the
literal finite even Gaussian periodization. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaShiftedGaussianFejer

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianFourierCyclicPeriodizationIncrement (cyclic_increment cyclic_increment_complement)
open GaussianFourierPeriodization (period periodBody period_at)
open GaussianFourierPeriodizationContinuity (period_bound period_canonical)
open GaussianFourierPeriodizationIncrement (incrementError incrementUnits)
open GaussianRationalCyclicShift (shiftedBody shifted_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bounded_difference)
open RationalArgmin (rationalLE)
open TwistThetaFejerApproximation (rowControls convolution convolution_approximation)
open TwistThetaFejerCyclicSupport (farWeightNumerator subst_farWeightNumerator cyclic_kernel_far)
open TwistThetaFejerGridMass (realKernelBody real_kernel_at)
open TwistThetaFejerNativeFar (nativeKernel)
open TwistThetaGaussParseval (gramBudget)
open TwistThetaGaussianPeriodizedFejer (phaseBudget subst_phaseBudget localNumerator localDenominator
  subst_localNumerator subst_localDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem local_radius (q c d P K H r : PTm n) {v w : PTm n}
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hH : Γ ⊢[PRAAx] le one H)
    (near : Γ ⊢[PRAAx] le (r*H) P)
    (sample : Γ ⊢[PRAAx] distanceBounded v w (incrementError q c d P K r) (incrementUnits q d P)) :
    Γ ⊢[PRAAx] distanceBounded v w (localNumerator q c d K H) (localDenominator q d H) := by
  have hU := unit_positive (Γ := Γ) q
  refine distance_radius_mono v w _ _ _ _ (positive_product _ _ (positive_product _ _ hd hP) hU)
    (positive_product _ _ (positive_product _ _ hd hH) hU) ?_ sample
  dsimp only [localNumerator, localDenominator, incrementError, incrementUnits]
  ipra_le 32*(𝔞 K)^2*𝔞 c*𝔞 d*(𝔞 (unit q))^2*sl near

theorem shifted_alternative (p q s P M c d K H a r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] le one H) (ha : Γ ⊢[PRAAx] lt a P) (hr : Γ ⊢[PRAAx] lt r P)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H) :
    Γ ⊢[PRAAx] distanceBounded (period q c d P K (rem (a+r) P)) (period q c d P K a)
      (localNumerator q c d K H) (localDenominator q d H) ⋎
      rationalLE (nativeKernel p P M r) (fraction (farWeightNumerator H) M) := by
  ipra_rcases le_total (r*H) P as close | away with [hP, hM, hd, hH, ha, hr, budget]
  · exact .orI₁ (local_radius q c d P K H r hP hd hH close
      (cyclic_increment q c d P K a r hP hd ha (le_of_lt hr)))
  · ipra_rcases le_total ((monus P r)*H) P as rear | both with [hP, hM, hd, hH, ha, hr, budget, away]
    · exact .orI₁ (local_radius q c d P K H (monus P r) hP hd hH rear
        (cyclic_increment_complement q c d P K a r hP hd ha (le_of_lt hr)))
    · exact .orI₂ (cyclic_kernel_far p s P M r H zero zero hP hM hH hr away both budget.andE₁
        budget.andE₂.andE₁ budget.andE₂.andE₂.andE₁ budget.andE₂.andE₂.andE₂.andE₁ budget.andE₂.andE₂.andE₂.andE₂)

private theorem controlled_row (p q s P M c d K H a r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] le one H) (ha : Γ ⊢[PRAAx] lt a P) (hr : Γ ⊢[PRAAx] lt r P)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H) :
    let x := GaussianFourierPeriodization.data q c d P K
    let v := period q c d P K a
    let w := inst2 (shiftedBody periodBody) r (GaussianRationalCyclicShift.data P a x)
    Γ ⊢[PRAAx] distanceBounded w v (num 8*K) one ⋏
      (distanceBounded w v (localNumerator q c d K H) (localDenominator q d H) ⋎
        rationalLE (inst2 realKernelBody r (TwistThetaFejerGridMass.data p P M)) (fraction (farWeightNumerator H) M)) := by
  intro x v w
  let i := rem (a+r) P
  have read := (shifted_at (Γ := Γ) periodBody P a x r).eqTrans (period_at q c d P K i)
  have bound := bounded_difference _ _ (num 4*K) one (num 4*K) one (le_refl one) (le_refl one)
    (period_bound (Γ := Γ) q c d P K i hP hd) (period_bound q c d P K a hP hd)
  refine .andI (distance_congr read.eqSymm (.eqRefl _) (by ipra_ring) (one_mul one) bound) ?_
  ipra_rcases shifted_alternative p q s P M c d K H a r hP hM hd hH ha hr budget as close | far
  · exact .orI₁ (distance_congr read.wk.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) close)
  · exact .orI₂ (RationalArgmin.rationalLE_congr (real_kernel_at p P M r).eqSymm (.eqRefl _) far)

/-- For every residue within the phase grid, the same numerical error
as at zero bounds the shifted discrete convolution. -/
theorem periodization_at_residue (p q s P M c d K H a : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] le one H) (ha : Γ ⊢[PRAAx] lt a P)
    (size : Γ ⊢[PRAAx] le M P) (clock : Γ ⊢[PRAAx] le (separationPrecision P) s)
    (budget : Γ ⊢[PRAAx] phaseBudget p s P M H) :
    let U := (M*P)*unit s
    let L := (M*M)*gramBudget P
    let E := localNumerator q c d K H
    let B := localDenominator q d H
    let C := (E*(L+U))*(M*one)+(farWeightNumerator H*(num 8*K))*(B*U)
    let T := (B*U)*(M*one)
    let x := GaussianFourierPeriodization.data q c d P K
    Γ ⊢[PRAAx] distanceBounded
      (convolution (shiftedBody periodBody) p P M (GaussianRationalCyclicShift.data P a x)) (period q c d P K a)
      (C*(one*U)+((num 4*K)*L)*T) (T*(one*U)) := by
  intro U L E B C T x
  let v := period q c d P K a
  let f := shiftedBody periodBody
  let y := GaussianRationalCyclicShift.data P a x
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (positive_product _ _ hd hH) (unit_positive q)
  have controls : Γ ⊢[PRAAx] rowControls f p P M y v E B (num 8*K) one (farWeightNumerator H) M := by
    ipra_enter [hi] with [hP, hM, hd, hH, ha, budget] using [x, y, v, E, B, Syn.shift, subst_phaseBudget,
      GaussianRationalCyclicShift.subst_data, GaussianFourierPeriodization.subst_data, GaussianFourierPeriodization.subst_period,
      TwistThetaFejerGridMass.subst_data, subst_localNumerator, subst_localDenominator, subst_farWeightNumerator,
      PTm.subst_mul]
    ipra_scope i sh Δ
    exact controlled_row (Γ := Δ) (sh p) (sh q) (sh s) (sh P) (sh M) (sh c) (sh d) (sh K) (sh H) (sh a) i
      hP hM hd hH ha hi budget
  exact convolution_approximation f p P M y v s E B (num 8*K) one (farWeightNumerator H) M (num 4*K) one
    hP hM size clock budget.andE₁ hB (le_refl one) hM (le_refl one) (period_canonical _ _ _ _ _ _)
    (period_bound q c d P K a hP hd) controls

#print axioms shifted_alternative
#print axioms periodization_at_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaShiftedGaussianFejer
