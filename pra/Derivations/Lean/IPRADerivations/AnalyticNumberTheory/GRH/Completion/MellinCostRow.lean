import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgeSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianCyclicExponentialSamples
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-!
# The moduli of the rows of the Mellin bridge are at most `2·3^{6·bl(N)+2} + 37`

`MellinBridgeSum.dirichlet_against_class` pays the power bridge at the integer `N` with
`rowCost N a b u v den` (`RawCharacterWeightedPhaseAgreement.rowCost`),

  `rowCost N … = 3·U(phase) + (U(weight) + U(phase) + 1) + 2`,

where `U f x = ⌈|f(0, x)|₁⌉ + 2` (`GaussianNameBounds.U`) is the computed disk of a name, the
phase name is the name of `N^{−i(u−v)/den}` (`ComplexPhase`) and the weight name is the
exponential name of `−(a/b)·log N` (`RawCharacterNamedAnchorExponential`). This module bounds
these moduli by reading the zeroth samples:

* `ceil_l1_le`, `radius_le`: if the zeroth sample of a name has modulus at most `M`, then
  `U f x ≤ 2M + 2` (the `ℓ¹` norm is at most twice the Euclidean norm).
* `phase_radius_le`: every phase sample has modulus at most `3`
  (`ComplexPhaseMagnitude.sample_bound_three`), so `U(phase) ≤ 8`.
* `exponent_radius_le`: the samples of the exponent `−(a/b)·log N` have modulus at most
  `bl(N)·a/b ≤ 3·bl(N)` for `a ≤ 3b` (`NonprincipalHarmonicLogDyadicBound`), so its disk is at
  most `R(N) = 2·(3·bl N) + 2`, `bl = binaryLength`.
* `weight_radius_le`: every sample of the exponential name on that disk has modulus at most
  `3^{R(N)}` (`GaussianCyclicExponentialSamples.exponential_bound`), so
  `U(weight) ≤ 2·weightCap N + 2`, `weightCap N = 3^{2·(3·bl N)+2}`.
* `row_cost_poly`: for `N ≥ 1`, `b ≥ 1`, `den ≥ 1`, `a ≤ 3b`,

      rowCost N a b u v den ≤ rowBound N = 2·3^{2·(3·bl N)+2} + 37,

  uniformly in `u`, `v`, `den`; since `2^{bl N} ≤ 2N`, this is a polynomial in `N` of fixed
  degree (`3^{6·bl N} ≤ (2N)^{6·log₂ 3}`).
* `row_bound_mono`, `cost_sum_bound`: `rowBound` is monotone, and
  `costSum T a b u v den ≤ T·rowBound T`.

The bounds are crude (a factor `2` at each disk) but they are explicit programs in `N` alone.

Not proved here: nothing is open; every statement is derived from its listed hypotheses
(`N ≥ 1`, `b ≥ 1`, `den ≥ 1`, `a ≤ 3b`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinCostRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open MellinBridgeSum (costSum costBody costData cost_body_at)
open RawCharacterWeightedPhaseAgreement (rowCost)
open RawCharacterNamedRationalPower (weightCoordinate weightData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Disks of names from their zeroth samples -/

/-- The integer ceiling of the `ℓ¹` norm is at most twice a Euclidean radius. -/
theorem ceil_l1_le (z M : PTm n) (h : Γ ⊢[PRAAx] bounded z M one) :
    Γ ⊢[PRAAx] le (GaussianGeneralFTAConstants.ceilL1 z) (two*M) := by
  unfold GaussianGeneralFTAConstants.ceilL1
  apply GaussianDescentClockArithmetic.ceiling_least _ _ _ (RationalArgmin.denominator_positive _)
  have c := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (GaussianGeneralFTAConstants.l1_natural_representation z)
    (GaussianEuclideanDistanceName.fraction_represents (two*M) one (le_refl one))
    (GaussianRationalL1Algebra.qL1_of_bounded z M one (le_refl one) h)
  exact le_congr (one_mul _) (mul_comm _ _) c

/-- The computed disk `U f x` of a name is at most `2M + 2` once its zeroth sample has modulus
at most `M`. -/
theorem radius_le (f : PR 2) (x M : PTm n) (h : Γ ⊢[PRAAx] bounded (ap2 f zero x) M one) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U f x) (two*M+two) := by
  unfold GaussianNameBounds.U GaussianNameBounds.ceiling GaussianNameBounds.initial
  exact add_le_add_right two (ceil_l1_le _ M h)

/-! ### The phase -/

/-- The disk of the phase name is at most `8`. -/
theorem phase_radius_le (N tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U ComplexPhase.nameF (ComplexPhase.data N tpos tneg den)) (num 8) :=
  le_congr (.eqRefl _) (by ipra_ring)
    (radius_le ComplexPhase.nameF (ComplexPhase.data N tpos tneg den) (num 3)
      (ComplexPhaseMagnitude.sample_bound_three zero N tpos tneg den (.andI hN hd)))

/-! ### The real weight -/

/-- The disk of the real exponent `−(a/b)·log N`. -/
def exponentCap (N : PTm n) : PTm n := two*(num 3*binaryLength N)+two

/-- The cap of the samples of the real weight `N^{−a/b}`. -/
def weightCap (N : PTm n) : PTm n := pw (num 3) (exponentCap N)

/-- The bound of the row modulus. -/
def rowBound (N : PTm n) : PTm n := two*weightCap N+num 37

ipra_subst exponentCap [GaussianRootSchedule.subst_binaryLength,PTm.subst_num,PTm.subst_mul,PTm.subst_add]
ipra_subst weightCap [subst_exponentCap,pw,subst_ap2,PTm.subst_num]
ipra_subst rowBound [subst_weightCap,PTm.subst_num,PTm.subst_mul,PTm.subst_add]

/-- The exponent `−(a/b)·log N` has computed disk at most `2·(3·bl N) + 2` when `a ≤ 3b`. -/
theorem exponent_radius_le (N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U RawCharacterNamedAnchorExponential.exponentF
      (RawCharacterNamedAnchorExponential.exponentData N (weightCoordinate a b))) (exponentCap N) := by
  let t := binaryLength N
  have s := NonprincipalHarmonicLogDyadicBound.named_exponent_sample_bounded (weightCoordinate a b) zero N t a b
    hN (binary_length_correct N).andE₁ hb (GaussianDominantPairAlgebra.radius_bounded a b hb)
  have hrad : Γ ⊢[PRAAx] le ((t*a)*one) ((num 3*t)*b) :=
    le_congr (Common.mul_one_right _).eqSymm (by ipra_ring) (mul_le_mul_left t h3)
  have s' := GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hb (le_refl one) hrad s
  exact radius_le _ _ _ s'

/-- The weight name `N^{−a/b}` has computed disk at most `2·weightCap N + 2`. -/
theorem weight_radius_le (N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U RawCharacterNamedAnchorExponential.nameF (weightData N a b))
      (two*weightCap N+two) := by
  let y := RawCharacterNamedAnchorExponential.exponentData N (weightCoordinate a b)
  let R := GaussianNameBounds.U RawCharacterNamedAnchorExponential.exponentF y
  have inp := GaussianGammaFiniteApproximantName.exponential_input _ y
    (RawCharacterNamedAnchorExponential.exponent_regular N (weightCoordinate a b) hN)
  have s := GaussianCyclicExponentialSamples.exponential_bound RawCharacterNamedAnchorExponential.exponentF R y zero inp
  have three : Γ ⊢[PRAAx] le one (num 3) := Common.one_le_succ (num 2)
  have grow : Γ ⊢[PRAAx] le (pw (num 3) R) (weightCap N) :=
    pw_le_pw_exp three (exponent_radius_le N a b hN hb h3)
  have s' := GaussianCoefficientNameBounds.bounded_radius_mono_one grow s
  exact radius_le RawCharacterNamedAnchorExponential.nameF (weightData N a b) _ s'

/-! ### The row modulus -/

/-- **Row cost.** The modulus of the power bridge at `N` is at most `rowBound N`. -/
theorem row_cost_poly (N a b u v den : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (h3 : Γ ⊢[PRAAx] le a (num 3*b)) :
    Γ ⊢[PRAAx] le (rowCost N a b u v den) (rowBound N) := by
  have hph := phase_radius_le N u v den hN hd
  have hw := weight_radius_le N a b hN hb h3
  have h1 := mul_le_mul_left (num 3) hph
  have h2 := add_le_add₂ hw hph
  have all := add_le_add_right two (add_le_add₂ h1 (add_le_add_right one h2))
  unfold rowCost GaussianNameArithmetic.multiplyModulus
  exact le_congr (.eqRefl _) (by unfold rowBound; ipra_ring) all

/-- `rowBound` is monotone. -/
theorem row_bound_mono {N M : PTm n} (h : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le (rowBound N) (rowBound M) := by
  have hl := GaussianRootScheduleOrder.binary_length_mono h
  have he : Γ ⊢[PRAAx] le (exponentCap N) (exponentCap M) :=
    add_le_add_right two (mul_le_mul_left two (mul_le_mul_left (num 3) hl))
  have hw : Γ ⊢[PRAAx] le (weightCap N) (weightCap M) := pw_le_pw_exp (Common.one_le_succ (num 2)) he
  exact add_le_add_right (num 37) (mul_le_mul_left two hw)

/-- One summand of `costSum`. -/
theorem cost_body_le (T a b u v den i : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] le (inst2 costBody i (costData a b u v den)) (rowBound T) :=
  le_congr (cost_body_at a b u v den i).eqSymm (.eqRefl _)
    (le_trans (row_cost_poly (succ i) a b u v den (Common.one_le_succ i) hb hd h3) (row_bound_mono hi))

/-- **Cost sum.** `costSum T a b u v den ≤ T·rowBound T`. -/
theorem cost_sum_bound (T a b u v den : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) :
    Γ ⊢[PRAAx] le (costSum T a b u v den) (T*rowBound T) := by
  unfold costSum
  apply sum_le_uniform_bound
  refine .allI (.impI ?_)
  have h3' : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift a) (num 3*Syn.shift b) := by
    simpa only [Syn.shift,PTm.subst_mul,PTm.subst_num] using Order.shift_le h3
  have key := cost_body_le (Syn.shift T) (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift den)
    (var 0) (Order.shift_one_le hb).wk (Order.shift_one_le hd).wk h3'.wk Prf.hyp0
  simpa only [costData,Syn.shift,subst_pairT,subst_rowBound] using key

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinCostRow
