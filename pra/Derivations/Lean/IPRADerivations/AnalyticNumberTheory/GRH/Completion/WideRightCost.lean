import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistScheduleErrors

/-!
# The row cost of the Mellin bridge on a wide strip `1 < Re s ≤ σ`

`MellinCostRow.row_cost_poly` bounds the modulus of the power bridge at the integer `N` for real
parts `a/b ≤ 3`: the exponent `−(a/b)·log N` has samples of modulus at most `bl(N)·a/b`, which is
at most `3·bl(N)`. The bound `3` is only a convenience: for any program `σ` with `a ≤ σ·b` the same
argument gives `σ·bl(N)`. This module restates the chain for an arbitrary `σ` (`bl = binaryLength`;
in the code `σ` is the argument `S`, since `ipra_subst` reserves the name `σ`):

* `exponentCapW σ N = 2·(σ·bl N) + 2`, `weightCapW σ N = 3^{exponentCapW σ N}`,
  `rowBoundW σ N = 2·weightCapW σ N + 37`; at `σ = 3` these are literally `exponentCap`,
  `weightCap`, `rowBound` of `MellinCostRow` (`row_bound_three`, by `rfl`).
* `exponent_radius_wide`, `weight_radius_wide`: the disks of the exponent and of the weight name
  `N^{−a/b}` for `a ≤ σ·b`.
* `row_cost_wide`: `rowCost N a b u v den ≤ rowBoundW σ N` for `N, b, den ≥ 1` and `a ≤ σ·b`,
  uniformly in `u, v, den`; since `2^{bl N} ≤ 2N` this is `O((2N)^{2σ·log₂3})`, a polynomial in `N`
  of degree depending on `σ` only.
* `row_bound_wide_mono`, `cost_sum_bound_wide`: `costSum T a b u v den ≤ T·rowBoundW σ T`.
* `twistBridgeCapW σ q b T` (the cap `twistBridgeCap` with `rowBoundW σ`) and
  `twist_bridge_small_wide`: `twistBridgeError q a b j H T·2^{m+2} ≤ 2^p` once
  `p ≥ bl(twistBridgeCapW σ q b T) + m + 2`.

Not proved here: nothing is open; each statement is derived from its listed hypotheses
(`N ≥ 1`, `b ≥ 1`, `den ≥ 1`, `a ≤ σ·b`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinBridgeSum (costSum costBody costData cost_body_at)
open MellinCostRow (radius_le phase_radius_le)
open MellinCostSchedule (pays)
open MellinTwistQuadrature (twistBridgeError)
open RawCharacterWeightedPhaseAgreement (rowCost)
open RawCharacterNamedRationalPower (weightCoordinate weightData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The programs -/

/-- The disk of the real exponent `−(a/b)·log N` for `a ≤ S·b`. -/
def exponentCapW (S N : PTm n) : PTm n := two*(S*binaryLength N)+two

/-- The cap of the samples of the real weight `N^{−a/b}`. -/
def weightCapW (S N : PTm n) : PTm n := pw (num 3) (exponentCapW S N)

/-- The bound of the row modulus. -/
def rowBoundW (S N : PTm n) : PTm n := two*weightCapW S N+num 37

ipra_subst exponentCapW [GaussianRootSchedule.subst_binaryLength,PTm.subst_num,PTm.subst_mul,PTm.subst_add]
ipra_subst weightCapW [subst_exponentCapW,pw,subst_ap2,PTm.subst_num]
ipra_subst rowBoundW [subst_weightCapW,PTm.subst_num,PTm.subst_mul,PTm.subst_add]

/-- At `S = 3` the wide bound is the bound of `MellinCostRow`. -/
theorem row_bound_three (N : PTm n) : rowBoundW (num 3) N = MellinCostRow.rowBound N := rfl

/-! ### The disks -/

/-- The exponent `−(a/b)·log N` has computed disk at most `2·(S·bl N) + 2` when `a ≤ S·b`. -/
theorem exponent_radius_wide (S N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hS : Γ ⊢[PRAAx] le a (S*b)) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U RawCharacterNamedAnchorExponential.exponentF
      (RawCharacterNamedAnchorExponential.exponentData N (weightCoordinate a b))) (exponentCapW S N) := by
  refine radius_le _ _ _ (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hb (le_refl one) ?_
    (NonprincipalHarmonicLogDyadicBound.named_exponent_sample_bounded (weightCoordinate a b) zero N (binaryLength N) a b
      hN (binary_length_correct N).andE₁ hb (GaussianDominantPairAlgebra.radius_bounded a b hb)))
  ipra_le! with [mul_le_mul_left (binaryLength N) hS]

/-- The weight name `N^{−a/b}` has computed disk at most `2·weightCapW S N + 2`. -/
theorem weight_radius_wide (S N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hS : Γ ⊢[PRAAx] le a (S*b)) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U RawCharacterNamedAnchorExponential.nameF (weightData N a b))
      (two*weightCapW S N+two) :=
  let y := RawCharacterNamedAnchorExponential.exponentData N (weightCoordinate a b)
  radius_le RawCharacterNamedAnchorExponential.nameF (weightData N a b) _
    (GaussianCoefficientNameBounds.bounded_radius_mono_one
      (pw_le_pw_exp (Common.one_le_succ (num 2)) (exponent_radius_wide S N a b hN hb hS))
      (GaussianCyclicExponentialSamples.exponential_bound RawCharacterNamedAnchorExponential.exponentF
        (GaussianNameBounds.U RawCharacterNamedAnchorExponential.exponentF y) y zero
        (GaussianGammaFiniteApproximantName.exponential_input _ y
          (RawCharacterNamedAnchorExponential.exponent_regular N (weightCoordinate a b) hN))))

/-! ### The row modulus and the cost sum -/

/-- **Row cost on the wide strip.** -/
theorem row_cost_wide (S N a b u v den : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (hS : Γ ⊢[PRAAx] le a (S*b)) :
    Γ ⊢[PRAAx] le (rowCost N a b u v den) (rowBoundW S N) := by
  have hph := phase_radius_le N u v den hN hd
  exact le_congr (.eqRefl _) (by unfold rowBoundW; ipra_ring)
    (add_le_add_right two (add_le_add₂ (mul_le_mul_left (num 3) hph)
      (add_le_add_right one (add_le_add₂ (weight_radius_wide S N a b hN hb hS) hph))))

/-- `rowBoundW S` is monotone. -/
theorem row_bound_wide_mono (S : PTm n) {N M : PTm n} (h : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le (rowBoundW S N) (rowBoundW S M) :=
  add_le_add_right (num 37) (mul_le_mul_left two (pw_le_pw_exp (Common.one_le_succ (num 2))
    (add_le_add_right two (mul_le_mul_left two (mul_le_mul_left S
      (GaussianRootScheduleOrder.binary_length_mono h))))))

/-- One summand of `costSum`. -/
theorem cost_body_wide (S T a b u v den i : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hS : Γ ⊢[PRAAx] le a (S*b)) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] le (inst2 costBody i (costData a b u v den)) (rowBoundW S T) :=
  le_congr (cost_body_at a b u v den i).eqSymm (.eqRefl _)
    (le_trans (row_cost_wide S (succ i) a b u v den (Common.one_le_succ i) hb hd hS) (row_bound_wide_mono S hi))

/-- **Cost sum on the wide strip.** `costSum T a b u v den ≤ T·rowBoundW S T`. -/
theorem cost_sum_bound_wide (S T a b u v den : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hS : Γ ⊢[PRAAx] le a (S*b)) :
    Γ ⊢[PRAAx] le (costSum T a b u v den) (T*rowBoundW S T) := by
  unfold costSum
  apply sum_le_uniform_bound
  ipra_enter [hi] with [hb, hd, hS] using [costData, subst_pairT, subst_rowBoundW]
  exact cost_body_wide _ _ _ _ _ _ _ (var 0) hb hd hS hi

/-! ### The twisted bridge error -/

/-- A bound of the numerator of the twisted bridge error at the cutoff `T`, for `a ≤ S·b`. -/
def twistBridgeCapW (S q b T : PTm n) : PTm n :=
  T*((binaryLength T*(succ (count q)*two))*((b*b*(b*b))*(T*rowBoundW S T+two)))

/-- **Twisted bridge error on the wide strip.** `twistBridgeError·2^{m+2} ≤ 2^p` once
`p ≥ binaryLength (twistBridgeCapW S q b T) + m + 2`. -/
theorem twist_bridge_small_wide (S q a b j H T m p : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hS : Γ ⊢[PRAAx] le a (S*b))
    (hp : Γ ⊢[PRAAx] le (binaryLength (twistBridgeCapW S q b T)+(m+two)) p) :
    Γ ⊢[PRAAx] le (twistBridgeError q a b j H T*unit (m+two)) (unit p) :=
  le_trans (mul_le_mul_right _
      (mul_le_mul_left T (mul_le_mul_left _ (mul_le_mul_left _
        (add_le_add_right two (cost_sum_bound_wide S T a b j (b*H) b hb hb hS))))))
    (le_trans (pays _ _) (unit_monotone hp))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightCost
