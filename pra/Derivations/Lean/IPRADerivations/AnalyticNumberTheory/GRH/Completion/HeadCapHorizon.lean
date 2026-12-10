import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinCap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedFloorReadiness

/-!
# The horizon conditions of the moving source at a small cutoff

Notation of `PrimeRemainderPairedSourceConfiguration`: a configuration `s` at an input `z` has the
harmonic mesh `M = mesh(p)` (`p` the later log clock) and the factorial horizon `H`
(`harmonicHorizon`), the argument of the common factorial of the Mangoldt weights; `H` is at least
twice the arithmetic horizon `L₀` of the left source, and
`PrimeRemainderSharedSourceGuards.configured_source_guards` gives, with no hypothesis,

  `M·C ≤ L₀`,   `M·2^(4C) ≤ L₀`,   `C = 2^(cutoffExponent(a³, R))`,

where `R` is the scan ratio of the configuration. By
`PrimeRemainderSharedScanSchedule.shared_scan_payments` the scan demand `p₀` of the configuration is
at most `C` (`p₀ ≤ lastCutoff ≤ C`), and the scan demand contains the free field `externalCutoff`
as a summand (`PrimeRemainderPairFineClock.cutoffDemand`). Hence, for every `k`:

  `k ≤ externalCutoff(s)(z)`   gives   `M·k ≤ H` and `M·2^(4k) ≤ H`.

These are the two horizon conditions of `PrimeRemainderHarmonicBound.smoothed_numerator_le` (the
harmonic bound of the smoothed prime sum and the Chebyshev horizon) at the integer cutoff `k`.

## Results (arbitrary terms, arbitrary context)

* `config_horizons`: the statement above for any configuration with scale `≥ 1` and fine
  denominator `≥ 1`;
* `moving_horizons`: the same for the moving configuration `movingConfig S t` of the cofinal near
  bound at any packed input `X` (its scale and its fine denominator are powers of two; its external
  cutoff is that of `S`);
* `cutoff_horizons`: **the four hypotheses of `smoothed_numerator_le` for
  `atCutoff (movingSource S t)` at `(k, X)`** from `1 ≤ k` and `k ≤ externalCutoff(S)(X)`;
* `node_horizons`: the same at the node `i` of a grid `G` for the node source
  (`S = liftInputs s₀`, `X = (k_i, x)`), from `k_i ≤ externalCutoff(s₀)(x)`: one lower bound on a
  free field of the configuration `s₀` at the datum.

Not proved here: nothing beyond the displayed hypotheses. The lower bound
`k_i ≤ externalCutoff(s₀)(x)` is a hypothesis; `externalCutoff` is a free field of the
configuration, and the cutoff floor `blockFloor` of the cofinal near bound does not read it
(`PrimeRemainderCofinalPlaces.cutoffWithPlaces` reads the moduli, the twist and the length only).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapHorizon

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderDyadicCutoffBound (right_cutoff_bounds)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderPairedSourceConfiguration
open PrimeRemainderSharedScanSchedule (sharedRatio shared_scan_payments)
open PrimeRemainderSharedSourceGuards (configured_source_guards)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open PrimeRemainderZerothGridSchedule (cutoffExponent)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingConfig movingSource)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NodeSourceDensity (nodeInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One configuration -/

/-- **The horizon of a configuration pays every cutoff below its external cutoff**: with `M` the
harmonic mesh and `H` the factorial horizon of the left source, `1 ≤ M`, `M·k ≤ H` and
`M·2^(4k) ≤ H` for `k ≤ externalCutoff`. -/
theorem config_horizons (s : Inputs) (x k : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt s.geometry.scale x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt (fineDenominator s) x))
    (hk : Γ ⊢[PRAAx] le k (scalarAt s.externalCutoff x)) :
    Γ ⊢[PRAAx] le one (scalarAt (originalSource s s.leftModulus).arithmetic.mesh x) ⋏
      le (scalarAt (originalSource s s.leftModulus).arithmetic.mesh x*k)
        (scalarAt (originalSource s s.leftModulus).arithmetic.horizon x) ⋏
      le (scalarAt (originalSource s s.leftModulus).arithmetic.mesh x*pw two (two*(two*k)))
        (scalarAt (originalSource s s.leftModulus).arithmetic.horizon x) := by
  let q := s.leftModulus
  let grid := commonGrid s
  let Q := fineDenominator s
  let W := centerBound s
  let demand := scanDemand s
  let M := scalarAt (originalSource s q).arithmetic.mesh x
  let L₀ := scalarAt (sourceStages s q).arithmeticHorizon x
  let L := scalarAt (harmonicHorizon s) x
  let A := pw (scalarAt grid.scale x) (num 3)
  let D := pw (scalarAt Q x) (succ (scalarAt grid.order x))
  let R := sharedRatio A (scalarAt W x) D (scalarAt demand x)
  let C := unit (cutoffExponent A R)
  have scanPaid := shared_scan_payments grid Q W demand x ha (coarse_grid_paid s x).andE₁ hQ
  have hp : Γ ⊢[PRAAx] le (scalarAt demand x) C :=
    le_trans scanPaid.andE₂.andE₁ (le_trans scanPaid.andE₂.andE₂.andE₁ scanPaid.andE₂.andE₂.andE₂.andE₁)
  have hext : Γ ⊢[PRAAx] le (scalarAt s.externalCutoff x) (scalarAt demand x) := by
    show Γ ⊢[PRAAx] le _ (scalarAt (s.externalCutoff+_) x)
    simp only [scalarAt, PTm.subst_add]
    exact le_add_right _ _
  have hkC : Γ ⊢[PRAAx] le k C := le_trans hk (le_trans hext hp)
  have paid := configured_source_guards (Γ := Γ) (seed s q) Q W demand (eulerStage s q)
    (logMinimum s) s.rootMin s.harmonicMin x
  have arithmetic := paid.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hM : Γ ⊢[PRAAx] le one M := arithmetic.andE₁
  have lin : Γ ⊢[PRAAx] le (M*C) L₀ := arithmetic.andE₂.andE₂.andE₁
  have cheb : Γ ⊢[PRAAx] le (M*pw two (two*(two*C))) L₀ := arithmetic.andE₂.andE₂.andE₂.andE₁
  have grow : Γ ⊢[PRAAx] le L₀ L := (harmonic_horizons_paid (Γ := Γ) s x).andE₁
  have h1 : Γ ⊢[PRAAx] le (M*k) L := le_trans (mul_le_mul_left M hkC) (le_trans lin grow)
  have h2 : Γ ⊢[PRAAx] le (M*pw two (two*(two*k))) L :=
    le_trans (mul_le_mul_left M (pw_le_pw_exp Common.one_le_two
      (mul_le_mul_left two (mul_le_mul_left two hkC)))) (le_trans cheb grow)
  exact .andI hM (.andI h1 h2)

/-! ### The moving configuration -/

/-- The scale of the moving configuration is a power of two. -/
theorem moving_scale_positive (S : Inputs) (t : PTm 1) (X : PTm n) :
    Γ ⊢[PRAAx] le one (scalarAt (movingConfig S t).geometry.scale X) := by
  show Γ ⊢[PRAAx] le one (scalarAt (PrimeRemainderAdmissibleScale.chosenNearScale NearRowsCofinal.cutoffCoordinate
    (PrimeRemainderCofinalNearScale.nearExponent t)) X)
  simp only [PrimeRemainderAdmissibleScale.chosenNearScale, scalarAt, pw, subst_ap2, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact pw_one_le Common.one_le_two _

/-- The fine denominator of the moving configuration is a power of two. -/
theorem moving_fine_positive (S : Inputs) (t : PTm 1) (X : PTm n) :
    Γ ⊢[PRAAx] le one (scalarAt (fineDenominator (movingConfig S t)) X) := by
  show Γ ⊢[PRAAx] le one (scalarAt (PrimeRemainderPairFineClock.pairFineDenominator _ _ _ _ _ _ _ _) X)
  simp only [PrimeRemainderPairFineClock.pairFineDenominator, scalarAt, unit, pw, subst_ap2, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  exact pw_one_le Common.one_le_two _

/-- **The horizon of the moving source pays every cutoff below the external cutoff of `S`.** -/
theorem moving_horizons (S : Inputs) (t : PTm 1) (X k : PTm n)
    (hk : Γ ⊢[PRAAx] le k (scalarAt S.externalCutoff X)) :
    Γ ⊢[PRAAx] le one (scalarAt (movingSource S t).mesh X) ⋏
      le (scalarAt (movingSource S t).mesh X*k) (scalarAt (movingSource S t).horizon X) ⋏
      le (scalarAt (movingSource S t).mesh X*pw two (two*(two*k)))
        (scalarAt (movingSource S t).horizon X) :=
  config_horizons (movingConfig S t) X k (moving_scale_positive S t X) (moving_fine_positive S t X) hk

/-- **The hypotheses of `PrimeRemainderHarmonicBound.smoothed_numerator_le` for
`atCutoff (movingSource S t)` at `(k, X)`**: the cutoff and the mesh are positive, and the horizon
pays the harmonic interval and the Chebyshev bound of the cutoff `k`. -/
theorem cutoff_horizons (S : Inputs) (t : PTm 1) (k X : PTm n)
    (h1 : Γ ⊢[PRAAx] le one k) (hk : Γ ⊢[PRAAx] le k (scalarAt S.externalCutoff X)) :
    Γ ⊢[PRAAx] le one (scalarAt (atCutoff (movingSource S t)).cutoff (pairT k X)) ⋏
      le one (scalarAt (atCutoff (movingSource S t)).mesh (pairT k X)) ⋏
      le (scalarAt (atCutoff (movingSource S t)).mesh (pairT k X)*
          scalarAt (atCutoff (movingSource S t)).cutoff (pairT k X))
        (scalarAt (atCutoff (movingSource S t)).horizon (pairT k X)) ⋏
      le (scalarAt (atCutoff (movingSource S t)).mesh (pairT k X)*
          pw two (two*(two*scalarAt (atCutoff (movingSource S t)).cutoff (pairT k X))))
        (scalarAt (atCutoff (movingSource S t)).horizon (pairT k X)) := by
  have h := moving_horizons (Γ := Γ) S t X k hk
  have eN := at_cutoff_value (Γ := Γ) (movingSource S t) k X
  have eM := at_cutoff_field (Γ := Γ) (movingSource S t).mesh k X
  have eH := at_cutoff_field (Γ := Γ) (movingSource S t).horizon k X
  exact .andI (le_congr (.eqRefl one) eN.eqSymm h1)
    (.andI (le_congr (.eqRefl one) eM.eqSymm h.andE₁)
      (.andI (le_congr (congrMul eM.eqSymm eN.eqSymm) eH.eqSymm h.andE₂.andE₁)
        (le_congr (congrMul eM.eqSymm (congrAp2 powF
          (congrMul (.eqRefl two) (congrMul (.eqRefl two) eN.eqSymm)) (.eqRefl two))) eH.eqSymm
          h.andE₂.andE₂)))

/-! ### A node -/

/-- **The horizon conditions at a node**: for the node source at the packed input `(k_i, x)` of the
node `i` of `G`, from `k_i ≤ externalCutoff(s₀)(x)`. -/
theorem node_horizons (G : Grid) (s₀ : Inputs) (i x : PTm n)
    (hExt : Γ ⊢[PRAAx] le (integerCutoff G i x) (scalarAt s₀.externalCutoff x)) :
    Γ ⊢[PRAAx]
      le one (scalarAt (atCutoff (movingSource (liftInputs s₀) (lift (blockOrder G)))).cutoff
        (pairT (integerCutoff G i x) (nodeInput G i x))) ⋏
      le one (scalarAt (atCutoff (movingSource (liftInputs s₀) (lift (blockOrder G)))).mesh
        (pairT (integerCutoff G i x) (nodeInput G i x))) ⋏
      le (scalarAt (atCutoff (movingSource (liftInputs s₀) (lift (blockOrder G)))).mesh
          (pairT (integerCutoff G i x) (nodeInput G i x))*
          scalarAt (atCutoff (movingSource (liftInputs s₀) (lift (blockOrder G)))).cutoff
            (pairT (integerCutoff G i x) (nodeInput G i x)))
        (scalarAt (atCutoff (movingSource (liftInputs s₀) (lift (blockOrder G)))).horizon
          (pairT (integerCutoff G i x) (nodeInput G i x))) ⋏
      le (scalarAt (atCutoff (movingSource (liftInputs s₀) (lift (blockOrder G)))).mesh
          (pairT (integerCutoff G i x) (nodeInput G i x))*
          pw two (two*(two*scalarAt (atCutoff (movingSource (liftInputs s₀) (lift (blockOrder G)))).cutoff
            (pairT (integerCutoff G i x) (nodeInput G i x)))))
        (scalarAt (atCutoff (movingSource (liftInputs s₀) (lift (blockOrder G)))).horizon
          (pairT (integerCutoff G i x) (nodeInput G i x))) :=
  cutoff_horizons (liftInputs s₀) (lift (blockOrder G)) (integerCutoff G i x) (nodeInput G i x)
    (right_cutoff_bounds (nodeNum G i x) (nodeDen G x) (unit_positive _)).andE₁
    (le_congr (.eqRefl _) (at_cutoff_field s₀.externalCutoff (integerCutoff G i x) x).eqSymm hExt)

#print axioms config_horizons
#print axioms moving_horizons
#print axioms cutoff_horizons
#print axioms node_horizons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapHorizon
