import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerGaussianGridFunding

/-! Evaluate the native Fejér convolution on the common Fourier mesh
and recover the literal seam with an independently funded error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCofinalSeam

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianFourierCofinalTransform (Grid)
open GaussianFourierPeriodization (period periodBody subst_period)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open TwistThetaFejerApproximation (convolution weightedBody)
open TwistThetaFejerCofinalInputs (head collar modes accuracy phase_funded phaseInput head_funded collar_funded far_funded)
open TwistThetaFejerFixedHeadPayment (seam_paid)
open TwistThetaFejerGaussianGridFunding (grid_funded)
open TwistThetaPeriodizedCofinalFourier (grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaussianGrid (t c d x : PTm n) : Grid n := grid (accuracy t c d) (modes t c d) c d x

def resolution (t c d x : PTm n) : PTm n :=
  let g := gaussianGrid t c d x
  (g.spatialDenominator*g.spatialPanels)*modes t c d

def phaseClock (t c d x : PTm n) : PTm n :=
  TwistThetaFejerCofinalInputs.phaseClock t (resolution t c d x) (modes t c d)
    (gaussianGrid t c d x).height (head t d) d (collar t c d)

def phaseInputAt (t c d x : PTm n) : PTm n :=
  phaseInput (phaseClock t c d x)
    (TwistThetaPeriodizedCofinalFourier.phaseClock (accuracy t c d) (modes t c d) c d)

def scheduledConvolution (t c d x : PTm n) : PTm n :=
  let g := gaussianGrid t c d x
  let P := resolution t c d x
  convolution periodBody (phaseInputAt t c d x) P (modes t c d) (GaussianFourierPeriodization.data g.clock c d P g.height)

def scheduledSeam (t c d x : PTm n) : PTm n :=
  let g := gaussianGrid t c d x
  period g.clock c d (resolution t c d x) g.height zero

theorem scheduled_seam (t c d x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] distanceBounded (scheduledConvolution t c d x) (scheduledSeam t c d x) (num 8) (unit t) := by
  let g := gaussianGrid t c d x
  let P := resolution t c d x
  let J := modes t c d
  let K := g.height
  let q := g.clock
  let N := head t d
  let L := monus K N
  let H := collar t c d
  let s := phaseClock t c d x
  let p := phaseInputAt t c d x
  let earlier := TwistThetaPeriodizedCofinalFourier.phaseClock (accuracy t c d) J c d
  have funded := grid_funded t c d x hd
  have hJ : Γ ⊢[PRAAx] le one J := Common.one_le_succ _
  have hP : Γ ⊢[PRAAx] le one P := le_trans hJ funded.andE₁.andE₁
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_succ _
  have shape : Γ ⊢[PRAAx] K ≐ N+L := eq_add_of_le funded.andE₁.andE₂
  have hour : Γ ⊢[PRAAx] le (two*c*((N+L)*(N+L))) (unit q) :=
    le_congr (congrMul (.eqRefl _) (congrMul shape shape)) (.eqRefl _) funded.andE₂.andE₁
  have phase := phase_funded (Γ := Γ) t P J K N d H earlier
  have raw := seam_paid p q s t P J c d N L H hP hJ hc hd hN hH funded.andE₁.andE₁ phase.andE₂.andE₁ phase.andE₁ hour
    (collar_funded t c d) funded.andE₂.andE₂ (head_funded t c d hc) (far_funded t c d) phase.andE₂.andE₂.andE₂.andE₁
  have average : Γ ⊢[PRAAx] scheduledConvolution t c d x ≐
      convolution periodBody p P J (GaussianFourierPeriodization.data q c d P (N+L)) := by
    change Γ ⊢[PRAAx] convolution periodBody p P J (GaussianFourierPeriodization.data q c d P K) ≐ _
    ipra_congr (convolution periodBody (var 0) (var 1) (var 2)
      (GaussianFourierPeriodization.data (var 3) (var 4) (var 5) (var 1) (var 6)) : PTm 7)
      with [.eqRefl p, .eqRefl P, .eqRefl J, .eqRefl q, .eqRefl c, .eqRefl d, shape]
      using [convolution, TwistThetaFejerWeightedErrors.average, GaussianFourierPeriodization.subst_data]
  have seam : Γ ⊢[PRAAx] scheduledSeam t c d x ≐ period q c d P (N+L) zero := by
    change Γ ⊢[PRAAx] period q c d P K zero ≐ _
    ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) zero : PTm 5)
      with [.eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, shape] using [subst_period]
  exact distance_congr average.eqSymm seam.eqSymm (.eqRefl _) (.eqRefl _) raw

#print axioms scheduled_seam

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCofinalSeam
