import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDualSynthesis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialFold
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerDampedTimeRate
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTangent

/-! A uniform approximation to the odd period at each conductor residue
gives the original reflected theta observation with explicit error.
The conductor occurs twice, in the finite sum and the physical scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryResidueComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCompactRiemannName (fraction_congr)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierOddPeriodization (period subst_period)
open GaussianFourierPhasePoint (point)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalExponentialTangent (fraction_one)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (columnFirst rowFirst rowSumBody row_sum_at)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded)
open RationalGaussianEmbedding (embed)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryDualColumns (matrix row_at)
open TwistThetaOrdinaryDualKernel (data subst_data kernel subst_kernel)
open TwistThetaOrdinaryDualSynthesis (synthesis)
open TwistThetaOrdinaryGaussClock (multiplier)
open TwistThetaOrdinaryOddSpatialFold (residueSum residue_row subst_params)
open TwistThetaOriginalTruncation (thetaSum character_unit)
open TwistThetaPoissonGaussWeight (reflectedSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (P U V : PTm n) : PTm n :=
  let b := fraction V (P*U)
  qmul (point false one one) (qmul b b)

ipra_subst factor [GaussianFourierPhasePoint.subst_point, subst_fraction, one]

def comparisons (p c d P K l N U V q z A B : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let r : PTm (n+1) := var 0
  .all (lt r (sh P) ⟶ distanceBounded (period (sh p) (sh c) (sh d) (sh P) (sh K) r)
    (qmul (factor (sh P) (sh U) (sh V)) (kernel (sh P) (sh l) r (sh N) (sh U) (sh V) (sh q) (sh z)))
    (sh A) (sh B))

ipra_subst comparisons [subst_period, subst_factor, subst_kernel, subst_distanceBounded,
  Syn.subst_shift, Syn.shift_subst]

private theorem swap (a b w : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b w) ≐ qmul b (qmul a w) := by ipra_gauss_eq

/-- Character weights have norm at most one on every residue. -/
theorem aggregate (p c d P K l N U V q z A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (rows : Γ ⊢[PRAAx] comparisons p c d P K l N U V q z A B) :
    Γ ⊢[PRAAx] distanceBounded (residueSum p c d P K)
      (qmul (factor P U V) (rowFirst matrix P N (data P l U V q z))) (P*A) B := by
  let f := rowSumBody matrix
  let x := pairT N (data P l U V q z)
  let b := factor P U V
  refine distance_congr (.eqRefl _) (sum_multiply f b P x) (.eqRefl _) (.eqRefl _) ?_
  unfold residueSum columnFirst
  apply qsum_distance_bounded _ _ _ _ _ _ _ hB
  ipra_enter [hr] with [hB, rows] using [x, b, subst_factor, subst_data, subst_params, subst_comparisons]
  simp only [← GaussianRationalFubini.column_sum_body_at]
  ipra_scope r sh Δ shifting [p, c, d, P, K, l, N, U, V, q, z]
  unfold comparisons at rows
  ipra_specialize rows at r as near with [hr] using [subst_period, subst_factor, subst_kernel, subst_distanceBounded]
  have left := residue_row (Γ := Δ) p' c' d' P' K' r
  have read := (row_sum_at (Γ := Δ) matrix r N' (data P' l' U' V' q' z')).eqTrans
    (row_at P' l' r N' U' V' q' z')
  have right := (multiply_body_at (Γ := Δ) f (factor P' U' V') r (pairT N' (data P' l' U' V' q' z'))).eqTrans
    ((qmul_congr (.eqRefl _) read).eqTrans (swap _ _ _))
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound _ _ _ _ _ hB (character_unit P' r) near)

private theorem regroup (a b i w : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul (qmul i (qmul b b)) w) ≐ qmul (qmul a b) (qmul (qmul i b) w) := by
  ipra_gauss_eq

private theorem cancel_scale (P U V w : PTm n)
    (hPU : Γ ⊢[PRAAx] le one (P*U)) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] qmul (fraction (P*U) V) (qmul (factor P U V) w) ≐
      qmul (qmul (point false one one) (embed (GaussianEuclideanDistanceName.fraction V (P*U)))) w := by
  let a := fraction (P*U) V
  let b := fraction V (P*U)
  let i := point false (one : PTm n) one
  have inverse := (fraction_product (P*U) V V (P*U) hV hPU).eqTrans
    ((fraction_congr _ _ _ _ (.eqRefl _) (mul_comm V (P*U))).eqTrans
      (fraction_one (P*U*V) (positive_product _ _ hPU hV)))
  refine (regroup a b i w).eqTrans ((qmul_congr inverse (.eqRefl _)).eqTrans ?_)
  refine Prf.eqTrans ?_ (qmul_congr (qmul_congr (.eqRefl _) (fraction_embedding V (P*U) hPU).eqSymm) (.eqRefl _))
  ipra_gauss_eq

/-- The unscaled odd period has a squared reciprocal multiplier.
After physical rescaling only one copy of V/(PU) remains. -/
theorem scaled (p c d P K l N U V q z A B : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (time : Γ ⊢[PRAAx] le U V)
    (hB : Γ ⊢[PRAAx] le one B) (rows : Γ ⊢[PRAAx] comparisons p c d P K l N U V q z A B) :
    let y := thetaSum plainBody N P V (P*U) one q zero z
    let target := reflectedSample (multiplier true P l) y P U V
    Γ ⊢[PRAAx] distanceBounded (qmul (fraction (P*U) V) (residueSum p c d P K))
      (qadd target target) (P*(P*A)) B := by
  have hPU := positive_product _ _ (le_trans Common.one_le_two hp.andE₁) hU
  have cap := fraction_bound (P*U) V P hV (mul_le_mul_left P time)
  have near := distance_mul_left_one hB cap (aggregate p c d P K l N U V q z A B hB rows)
  have read := (cancel_scale P U V _ hPU hV).eqTrans (synthesis P l N U V q z hp odd class7)
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) near

#print axioms aggregate
#print axioms scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryResidueComparison
