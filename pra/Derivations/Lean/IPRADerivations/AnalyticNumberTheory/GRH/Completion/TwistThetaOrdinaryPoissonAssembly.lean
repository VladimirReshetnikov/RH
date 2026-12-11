import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryResidueComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPoissonInterval

/-! Assemble the odd Poisson comparison at one time. Each approximation
is to the doubled sample, so averaging the errors costs no precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPoissonAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalExponentialTangent (sum_to_one)
open GaussianRationalFiniteSum (sum_canonical sum_index_congr)
open GaussianRationalHorner (canonical qmul qadd qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open TwistThetaOrdinaryAmplitudes (plainBody)
open TwistThetaOrdinaryGaussClock (energyClock multiplier)
open TwistThetaOrdinaryOddSpatialFold (residueSum)
open TwistThetaOrdinaryPoissonInterval (atTime sample at_time_of_sample)
open TwistThetaOrdinaryResidueComparison (comparisons scaled)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPoissonGaussWeight (reflectedSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem half_double (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul (fraction one two) (qadd x x) ≐ x := by
  have halves := sum_to_one (Γ := Γ) one one two Common.one_le_two (by ipra_ring)
  refine Prf.eqTrans ?_ ((qmul_congr (.eqRefl x) halves).eqTrans (qmul_one_right x hx))
  ipra_gauss_eq

theorem of_doubled (x y w D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] canonical x) (hy : Γ ⊢[PRAAx] canonical y)
    (first : Γ ⊢[PRAAx] distanceBounded w (qadd x x) one D)
    (second : Γ ⊢[PRAAx] distanceBounded w (qadd y y) one D) :
    Γ ⊢[PRAAx] distanceBounded x y one D := by
  have half : Γ ⊢[PRAAx] bounded (fraction one two) one two :=
    bound_congr (fraction_is_radius_point one two Common.one_le_two).eqSymm (.eqRefl _) (.eqRefl _)
      (radius_bounded one two Common.one_le_two)
  have joined := distance_triangle_same _ _ _ _ _ _ hD (distance_symmetric _ _ _ _ hD first) second
  have near := distance_congr (half_double x hx) (half_double y hy) (.eqRefl _) (.eqRefl _)
    (distance_mul_left Common.one_le_two hD half joined)
  ipra_radius_mono near with [hD]

/-- Error denominator before summing the residues and applying the physical scale. -/
def modeAccuracy (P D : PTm n) : PTm n := P*(P*D)

ipra_subst modeAccuracy

/-- Both cutoff extensions are computed from the actual lengths. The
three observation clocks need only respect their individual floors. -/
theorem at_time_of_residues (P U V D z N S p q L F r s l m c d K : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (time : Γ ⊢[PRAAx] le U V)
    (low : Γ ⊢[PRAAx] le N L) (high : Γ ⊢[PRAAx] le S F)
    (hr : Γ ⊢[PRAAx] le p r) (hs : Γ ⊢[PRAAx] le q s)
    (hg : Γ ⊢[PRAAx] le (energyClock P D) l) :
    let x := thetaSum plainBody L P U V one r zero z
    (Γ ⊢[PRAAx] distanceBounded (qmul (fraction (P*U) V) (residueSum m c d P K))
      (qadd x x) one D) →
    (Γ ⊢[PRAAx] comparisons m c d P K l F U V s z one (modeAccuracy P D)) →
    (Γ ⊢[PRAAx] atTime true P U V D z N S p q) := by
  intro x spatial modes
  let y := reflectedSample (multiplier true P l) (thetaSum plainBody F P V (P*U) one s zero z) P U V
  let w := qmul (fraction (P*U) V) (residueSum m c d P K)
  have hP := le_trans Common.one_le_two hp.andE₁
  have hB : Γ ⊢[PRAAx] le one (modeAccuracy P D) := by ipra_pos with [hP, hD] using [modeAccuracy]
  have raw := scaled m c d P K l F U V s z one (modeAccuracy P D) hp odd class7 hU hV time hB modes
  have dual : Γ ⊢[PRAAx] distanceBounded w (qadd y y) one D := by
    exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ hB hD
      (by ipra_le! using [modeAccuracy]) raw
  have close := of_doubled x y w D hD (sum_canonical _ _ _) (qmul_canonical _ _) spatial dual
  apply at_time_of_sample true P U V D z N S p q (monus L N) (monus F S) r s l
  unfold sample
  refine .andI hr (.andI hs (.andI hg ?_))
  exact distance_congr (sum_index_congr _ (eq_add_of_le low) (.eqRefl _))
    (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (sum_index_congr _ (eq_add_of_le high) (.eqRefl _))))
    (.eqRefl _) (.eqRefl _) close

#print axioms of_doubled
#print axioms at_time_of_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryPoissonAssembly
