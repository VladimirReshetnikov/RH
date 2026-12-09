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
  unfold RawCharacterFractionalLogRetiming.rowBudget
  exact le_trans (le_congr (.eqRefl one) ((one_mul _).eqSymm.eqTrans (congrMul (pw_zero B).eqSymm (.eqRefl _)))
    (le_trans (positive_product _ _ (pw_one_le (Common.one_le_succ (num 2)) (num 8)) (Common.one_le_succ (num 3)))
      (le_add_left _ _))) (le_add_left _ _)

/-- **The head precision is exponential in the requested precision.** -/
theorem unit_le_head_precision (r b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (unit r) (headPrecision r b) := by
  let s := nameClock r b
  let ρ := tailIndex s zero b
  let X := stage ρ zero b*RawCharacterFractionalLogRetiming.rowBudget (ρ*stride zero b) zero
  have hρ : Γ ⊢[PRAAx] le ρ (ρ*stride zero b) := by
    unfold stride
    ipra_le! with [mul_le_mul_left ρ hb]
  exact le_trans (unit_monotone (le_trans (TwistScheduleCutoff.name_clock_later r b)
      (le_trans (le_trans (le_succ_self s) (le_add_right _ _)) hρ)))
    (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (row_budget_positive _)))
      (le_trans (le_trans (le_add_left X (num 7)) (le_add_left _ (succ s)))
        (le_trans (le_add_right _ (observationClock s one b)) (le_trans (le_add_right _ _) (le_add_left _ (num 7))))))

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
  have hpM : Γ ⊢[PRAAx] le (unit p) (GammaEulerConstantName.mesh p*N) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (unit p) hN))
      (mul_le_mul_right N (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit p) (Common.one_le_succ (num 3)))))
  have hpk : Γ ⊢[PRAAx] le p k :=
    .orE (lt_or_le k p) (le_lt_absurd _ (le_trans hpM.wk hk.wk) (GaussianBalancedRadiusArithmetic.unit_strict k p Prf.hyp0)) Prf.hyp0
  refine not_succ_le_self k φ (le_trans (by ipra_le! with [mul_le_mul_left (two*(succ k+num 4)) hB] :
      Γ ⊢[PRAAx] le (succ k) ((two*(succ k+num 4))*((num 12)*B)+one))
    (le_trans (le_trans (le_congr ?_ (.eqRefl _) (Common.mul_le_mul
        (Common.mul_le_mul hc (le_refl ((two*(succ k+num 4))*((num 12)*B)+one))) (unit_positive e))) hE)
      (le_trans hEp hpk)))
  ipra_ring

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
  exact mesh_route_circular r b E (scalarAt g.source.cutoff x) k _ e (scalarAt BM x) φ hb
    (le_congr (.eqRefl _) hB.eqSymm (positive_product _ _ hb hb)) (Common.one_le_succ _) hN hEr
    (le_congr (congrMul mesh (.eqRefl _)) (.eqRefl _) hk) hE

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleCircular
