import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EndpointDecayHarmonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistScheduleCutoff

/-!
# The head precision is exponential, so the mesh-dependent harmonic bound is vacuous on the schedules

`EndpointDecayHarmonic.decay_error_small` pays the decayed quadrature error with
`c·(2(k+5)·12B + 1)·2^e ≤ E` under `M·N ≤ 2^k`, `M` the mesh of the source. In every schedule of the Mellin
quadrature the mesh is `M = mesh p = 4·2^p` with `p = headPrecision r b`, and the requested precision `r` pays
`bl E` (`TwistScheduleSmall.level_mass`; the bridge level alone pays `bl(E^W)`). The head precision contains the
observation clock of the character names, `observationClock s 0 b ≥ 2^{ρ·b}·rowBudget(ρ·b, 0)` with
`ρ = tailIndex s 0 b ≥ s + 1`, `s = nameClock r b ≥ r`: it is exponential in `r`. Results:

* `row_budget_positive`: `1 ≤ rowBudget B 0` (its last summand is `B^0·(… + 3^8·4)`).
* `unit_le_head_precision`: `2^r ≤ headPrecision r b` for `b ≥ 1`.
* `mesh_route_circular`: if `b ≥ 1`, `B ≥ 1`, `c ≥ 1`, `1 ≤ N`, `bl E ≤ r`,
  `mesh(headPrecision r b)·N ≤ 2^k` and `c·(2(k+5)·12B + 1)·2^e ≤ E`, then any formula is derivable: `E ≤ 2^r ≤ p`,
  `2^p ≤ M·N ≤ 2^k` gives `p ≤ k`, and the bound on `E` gives `k < E`.
* `decay_error_small_vacuous`: the hypotheses `hN`, `hk`, `hE` of `decay_error_small` at a source whose mesh is
  `mesh(headPrecision r b)` with `bl E ≤ r` and `B = b²` are contradictory.

So the route suggested at the end of `EndpointDecayHarmonic` (choose `E` above `(count q+1)·2^e·(24B·(p(E) + …))`)
is circular: `p(E) ≥ 2^{bl E} > E`. The cure is `DecayScheduleHarmonic.harmonic_mass_le_cutoff`, which bounds the
harmonic mass by `2(k+4)·S` under `N ≤ 2^k` alone (no `log M`).

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleCircular

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RawCharacterFractionalLogName (observationClock tailIndex)
open RawCharacterFractionalLogTail (stage)
open RawCharacterFractionalLogWeight (stride)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headPrecision nameClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row budget at order zero is positive. -/
theorem row_budget_positive (B : PTm n) : Γ ⊢[PRAAx] le one (RawCharacterFractionalLogRetiming.rowBudget B zero) := by
  have hC : Γ ⊢[PRAAx] le one (pw (num 3 : PTm n) (num 8)) := pw_one_le (Common.one_le_succ (num 2)) (num 8)
  have h1 : Γ ⊢[PRAAx] le one (pw (num 3 : PTm n) (num 8)*num 4) := positive_product _ _ hC (Common.one_le_succ (num 3))
  have e0 : Γ ⊢[PRAAx] pw B zero ≐ one := pw_zero B
  unfold RawCharacterFractionalLogRetiming.rowBudget
  exact le_trans (le_congr (.eqRefl one) ((one_mul _).eqSymm.eqTrans (congrMul e0.eqSymm (.eqRefl _)))
    (le_trans h1 (le_add_left _ _))) (le_add_left _ _)

/-- **The head precision is exponential in the requested precision.** -/
theorem unit_le_head_precision (r b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (unit r) (headPrecision r b) := by
  let s := nameClock r b
  let ρ := tailIndex s zero b
  let X := stage ρ zero b*RawCharacterFractionalLogRetiming.rowBudget (ρ*stride zero b) zero
  have hrs : Γ ⊢[PRAAx] le r s := TwistScheduleCutoff.name_clock_later r b
  have hsρ : Γ ⊢[PRAAx] le s ρ := le_trans (le_succ_self s) (le_add_right _ _)
  have hρb : Γ ⊢[PRAAx] le (ρ*one) (ρ*b) := mul_le_mul_left ρ hb
  have hρ : Γ ⊢[PRAAx] le ρ (ρ*stride zero b) := by
    unfold stride
    ipra_le! with [hρb]
  have h1 : Γ ⊢[PRAAx] le (unit r) (stage ρ zero b) := unit_monotone (le_trans hrs (le_trans hsρ hρ))
  have h2 : Γ ⊢[PRAAx] le (stage ρ zero b) X :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (row_budget_positive _))
  have h3 : Γ ⊢[PRAAx] le X (observationClock s zero b) := le_trans (le_add_left X (num 7)) (le_add_left _ (succ s))
  have h4 : Γ ⊢[PRAAx] le (observationClock s zero b) (headPrecision r b) :=
    le_trans (le_add_right _ (observationClock s one b)) (le_trans (le_add_right _ _) (le_add_left _ (num 7)))
  exact le_trans h1 (le_trans h2 (le_trans h3 h4))

/-- **The mesh-dependent harmonic route is circular.** -/
theorem mesh_route_circular (r b E N k c e B : PTm n) (φ : Fm PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one c)
    (hN : Γ ⊢[PRAAx] le one N) (hEr : Γ ⊢[PRAAx] le (binaryLength E) r)
    (hk : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision r b)*N) (pw two k))
    (hE : Γ ⊢[PRAAx] le ((c*((two*(succ k+num 4))*((num 12)*B)+one))*unit e) E) :
    Γ ⊢[PRAAx] φ := by
  let p := headPrecision r b
  have hEp : Γ ⊢[PRAAx] le E p :=
    le_trans (binary_length_correct E).andE₁ (le_trans (unit_monotone hEr) (unit_le_head_precision r b hb))
  have hpN : Γ ⊢[PRAAx] le (unit p*one) (unit p*N) := mul_le_mul_left (unit p) hN
  have a1 : Γ ⊢[PRAAx] le (unit p) (unit p*N) := le_congr (Common.mul_one_right _) (.eqRefl _) hpN
  have a2 : Γ ⊢[PRAAx] le (unit p*N) ((num 4*unit p)*N) :=
    mul_le_mul_right N (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit p) (Common.one_le_succ (num 3))))
  have hpM : Γ ⊢[PRAAx] le (unit p) (GammaEulerConstantName.mesh p*N) := le_trans a1 a2
  have hpk : Γ ⊢[PRAAx] le p k := by
    refine .orE (lt_or_le k p) ?_ Prf.hyp0
    have lt : (lt k p :: Γ) ⊢[PRAAx] lt (unit k) (unit p) :=
      GaussianBalancedRadiusArithmetic.unit_strict k p Prf.hyp0
    exact le_lt_absurd _ (le_trans hpM.wk hk.wk) lt
  have hkB : Γ ⊢[PRAAx] le ((two*(succ k+num 4))*one) ((two*(succ k+num 4))*B) := mul_le_mul_left _ hB
  have hka : Γ ⊢[PRAAx] le (succ k) ((two*(succ k+num 4))*((num 12)*B)+one) := by ipra_le! with [hkB]
  have hac : Γ ⊢[PRAAx] le ((one*((two*(succ k+num 4))*((num 12)*B)+one))*one)
      ((c*((two*(succ k+num 4))*((num 12)*B)+one))*unit e) :=
    Common.mul_le_mul (Common.mul_le_mul hc (le_refl _)) (unit_positive e)
  have haE : Γ ⊢[PRAAx] le ((two*(succ k+num 4))*((num 12)*B)+one) E :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) hac) hE
  exact not_succ_le_self k φ (le_trans hka (le_trans haE (le_trans hEp hpk)))

/-- **`decay_error_small` is vacuous on a schedule whose mesh is `mesh(headPrecision r b)` with `bl E ≤ r`.**
Its hypotheses `hN`, `hk`, `hE` (with `B = b²`, `c = count q + 1`) derive every formula. -/
theorem decay_error_small_vacuous (g : Grid) (BM : PTm 1) (r b q k e E x : PTm n) (φ : Fm PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hEr : Γ ⊢[PRAAx] le (binaryLength E) r)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (headPrecision r b))
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (hN : Γ ⊢[PRAAx] le one (scalarAt g.source.cutoff x))
    (hk : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (pw two k))
    (hE : Γ ⊢[PRAAx] le ((succ (GeneratedExponentTables.count q)*((two*(succ k+num 4))*((num 12)*scalarAt BM x)+one))*
      unit e) E) :
    Γ ⊢[PRAAx] φ := by
  have hbb : Γ ⊢[PRAAx] le one (b*b) := positive_product _ _ hb hb
  have hB1 : Γ ⊢[PRAAx] le one (scalarAt BM x) := le_congr (.eqRefl _) hB.eqSymm hbb
  have hk' : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision r b)*scalarAt g.source.cutoff x) (pw two k) :=
    le_congr (congrMul mesh (.eqRefl _)) (.eqRefl _) hk
  exact mesh_route_circular r b E (scalarAt g.source.cutoff x) k _ e (scalarAt BM x) φ hb hB1
    (Common.one_le_succ _) hN hEr hk' hE

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleCircular
