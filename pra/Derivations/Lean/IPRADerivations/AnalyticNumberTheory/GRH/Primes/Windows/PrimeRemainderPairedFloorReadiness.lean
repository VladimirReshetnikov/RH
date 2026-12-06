import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedSourceConfiguration

/-! The common factorial and specific minimum log stage pay the
ordinary integer rounding conditions for the actual paired sources. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedFloorReadiness

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (withHarmonicSlope)
open GaussianCoefficientNameBounds (unit)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderPairedSourceConfiguration
open PrimeRemainderSharedScanSchedule (sharedRatio shared_scan_payments)
open PrimeRemainderSharedSourceGuards (configured_source_guards)
open PrimeRemainderWindowFloorPayment (meshBudget)
open PrimeRemainderWindowFloorReadiness (floorLogStage floor_log_stage_at floor_source_at_paid_horizon)
open PrimeRemainderWindowSignedTransfer (floorSourceReady)
open PrimeRemainderZerothGridSchedule (cutoffExponent)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem double_harmonic_interval (S M L H : PTm n)
    (block : Γ ⊢[PRAAx] le (M*succ S) L) (later : Γ ⊢[PRAAx] le (two*L) H) :
    Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (succ S) S M) H := by
  have narrow : Γ ⊢[PRAAx] le (M*(succ S+S)) (two*(M*succ S)) :=
    le_congr (mul_add M (succ S) S).eqSymm (by ipra_ring)
      (add_le_add_left (M*succ S) (mul_le_mul_left M (le_succ_self S)))
  exact le_trans narrow (le_trans (mul_le_mul_left two block) later)

private theorem source_floor_paid (s : Inputs) (q : PTm 1) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt s.geometry.scale x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt (fineDenominator s) x))
    (hLater : Γ ⊢[PRAAx] le (two*scalarAt (sourceStages s q).arithmeticHorizon x)
      (scalarAt (harmonicHorizon s) x)) :
    let g := originalSource s q
    Γ ⊢[PRAAx] floorSourceReady g x ⋏
      le (meshBudget (commonGrid s) x (scalarAt s.exponent x)) (scalarAt g.arithmetic.mesh x) := by
  intro g
  let grid := commonGrid s
  let Q := fineDenominator s
  let W := centerBound s
  let demand := scanDemand s
  let X := scalarAt (lastCutoff g.grid g.horizon) x
  let S := scalarAt grid.denominator x
  let M := scalarAt g.arithmetic.mesh x
  let L₀ := scalarAt (sourceStages s q).arithmeticHorizon x
  let L := scalarAt (harmonicHorizon s) x
  let p := scalarAt (sourceStages s q).log x
  let A := pw (scalarAt grid.scale x) (num 3)
  let D := pw (scalarAt Q x) (succ (scalarAt grid.order x))
  let R := sharedRatio A (scalarAt W x) D (scalarAt demand x)
  let C := unit (cutoffExponent A R)
  have scanPaid := shared_scan_payments grid Q W demand x ha (coarse_grid_paid s x).andE₁ hQ
  have cap : Γ ⊢[PRAAx] le X C := scanPaid.andE₂.andE₂.andE₂.andE₁
  have paid := configured_source_guards (Γ := Γ) (seed s q) Q W demand (eulerStage s q)
    (logMinimum s) s.rootMin s.harmonicMin x
  have arithmetic := paid.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hM : Γ ⊢[PRAAx] le one M := arithmetic.andE₁
  have block : Γ ⊢[PRAAx] le (M*succ S) L₀ := arithmetic.andE₂.andE₁
  have cheb : Γ ⊢[PRAAx] le (M*pw two (two*(two*C))) L₀ := arithmetic.andE₂.andE₂.andE₂.andE₁
  have grow : Γ ⊢[PRAAx] le L₀ L :=
    le_trans (le_congr (one_mul L₀) (.eqRefl _) (mul_le_mul_right L₀ Common.one_le_two)) hLater
  have hInterval := double_harmonic_interval S M L₀ L block hLater
  have hCheb : Γ ⊢[PRAAx] le (M*pw two (two*(two*X))) L := by
    have source := mul_le_mul_left M (pw_le_pw_exp Common.one_le_two
      (mul_le_mul_left two (mul_le_mul_left two cap)))
    exact le_trans source (le_trans cheb grow)
  have meshRead : M = GammaEulerConstantName.mesh p := by
    change scalarAt (GammaEulerConstantName.mesh (sourceStages s q).log) x = GammaEulerConstantName.mesh p
    exact GammaEulerConstantName.subst_mesh _ _
  have minimum : Γ ⊢[PRAAx] le (floorLogStage grid x (scalarAt s.exponent x)) p := by
    have read : scalarAt (logMinimum s) x = scalarAt s.logMin x+floorLogStage grid x (scalarAt s.exponent x) := by
      change scalarAt (s.logMin+floorLogStage grid (var 0) s.exponent) x = _
      have sum : scalarAt (s.logMin+floorLogStage grid (var 0) s.exponent) x =
          scalarAt s.logMin x+scalarAt (floorLogStage grid (var 0) s.exponent) x := PTm.subst_add _ _ _
      rw [sum,floor_log_stage_at]
    have before : Γ ⊢[PRAAx] le (floorLogStage grid x (scalarAt s.exponent x)) (scalarAt (logMinimum s) x) :=
      read.symm ▸ le_add_left _ _
    exact le_trans before paid.andE₁
  have ready := floor_source_at_paid_horizon grid g x (scalarAt s.exponent x) p
    minimum (meshRead ▸ .eqRefl _) hM hInterval hCheb
  have stored : withHarmonicSlope g = g := rfl
  exact stored ▸ ready

/-- Both actual centered sources satisfy the ordinary selector's
harmonic and mesh conditions at their stored factorial argument. -/
theorem pair_floor_paid (s : Inputs) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt s.geometry.scale x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt (fineDenominator s) x)) :
    let f := originalSource s s.leftModulus
    let g := originalSource s s.rightModulus
    let B := meshBudget (commonGrid s) x (scalarAt s.exponent x)
    Γ ⊢[PRAAx] (floorSourceReady f x ⋏ le B (scalarAt f.arithmetic.mesh x)) ⋏
      (floorSourceReady g x ⋏ le B (scalarAt g.arithmetic.mesh x)) := by
  intro f g B
  have horizon := doubled_harmonic_horizons_paid (Γ := Γ) s x
  exact .andI (source_floor_paid s s.leftModulus x ha hQ horizon.andE₁)
    (source_floor_paid s s.rightModulus x ha hQ horizon.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPairedFloorReadiness
