import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianRescaling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelSchedule

/-! The actual finite theta integrand is controlled on a whole detector
panel, with independent rational encodings for the sampling and test nodes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelRefinement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents fraction_order)
open GaussianNamedSmallPerturbationTransport (budgetDenominator denominator_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents nonnegative_of_representation)
open GaussianRationalMetric (distanceBounded qnormSq qnormSq_represents comparison_to_cleared)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalConvexClockRescale (fraction_rescale)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalSquareRootBounds (square)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaDetectorPanelMass (add_fraction_same)
open TwistThetaGaussianParityVariation (sample subst_sample)
open TwistThetaGaussianRescaling (original_weight_rescale)
open TwistThetaOriginalCoefficients (subst_originalData)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum character_unit)
open TwistThetaPanelIntegrand (detector_integrand_upper)
open TwistThetaPanelSchedule (mesh precision precision_paid mesh_small variation_paid)
open TwistThetaPanelVariation (rowNumerator prime_sample_at original_theta_panel_variation)
open TwistThetaTruncationAtNode (lowerSample)
open TwistThetaTruncationGrid (rootScale)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem theta_rescaling_distance (f : PTm 2) (N r U V k j p q x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hk : Γ ⊢[PRAAx] le one k)
    (hj : Γ ⊢[PRAAx] le j one) (high : Γ ⊢[PRAAx] le U (num 16*V))
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f N r (U*k) (V*k) j p x z) (thetaSum f N r U V j q x z)
      (N*((num 16*N)*(unit p+unit q))) (unit p*unit q) := by
  have hD : Γ ⊢[PRAAx] le one (unit p*unit q) := by ipra_pos with [unit_positive p, unit_positive q]
  apply QSumTactics.qsum_distance_bounded _ _ _ _ _ _ _ hD
  ipra_enter [hi] with [hN, hV, hk, hj, high, coef, hD] using [subst_originalData, subst_unitAmplitudes,
    GaussianCoefficientNameBounds.subst_unit]
  let Δ : List (Fm PTm (n+1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let a : PTm (n+1) := succ (var 0)
  let u := Syn.shift U
  let v := Syn.shift V
  let k' := Syn.shift k
  let m := num 16*Syn.shift N
  have hN' : Δ ⊢[PRAAx] le one (Syn.shift N) := hN
  have hi' : Δ ⊢[PRAAx] le a (Syn.shift N) := hi
  have high' : Δ ⊢[PRAAx] le u (num 16*v) := high
  have hM : Δ ⊢[PRAAx] le one m := by ipra_pos with [hN'] using [m]
  have cap : Δ ⊢[PRAAx] le (a*u) (m*v) :=
    le_congr (.eqRefl _) (by dsimp only [m]; ipra_ring) (Common.mul_le_mul hi' high')
  have near := original_weight_rescale (a*u) v k' (Syn.shift j) (Syn.shift z) m (Syn.shift p) (Syn.shift q)
    hV hk hM hj cap
  have shift : Δ ⊢[PRAAx] sample ((a*u)*k') (v*k') (Syn.shift j) (Syn.shift z) (Syn.shift p) ≐
      sample (a*(u*k')) (v*k') (Syn.shift j) (Syn.shift z) (Syn.shift p) := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [(by ipra_ring), .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _]
  have phase := bounded_product_one_right (le_refl one) (character_unit (Syn.shift r) a)
    (amplitude_at f (Syn.shift N) (Syn.shift x) (var 0) coef hi)
  have unitPhase := bound_congr (.eqRefl _) (one_mul one) (.eqRefl _) phase
  have product := distance_mul_left_one hD unitPhase (distance_congr shift (.eqRefl _) (.eqRefl _) (.eqRefl _) near)
  exact distance_congr (prime_sample_at f (var 0) (Syn.shift r) (u*k') (v*k') (Syn.shift j) (Syn.shift p)
      (Syn.shift x) (Syn.shift z)).eqSymm
    (prime_sample_at f (var 0) (Syn.shift r) u v (Syn.shift j) (Syn.shift q) (Syn.shift x) (Syn.shift z)).eqSymm
    (one_mul _) (.eqRefl _) product

private theorem rescale_paid (N J p q : PTm n)
    (clockP : Γ ⊢[PRAAx] le (precision N J) p) (clockQ : Γ ⊢[PRAAx] le (precision N J) q) :
    Γ ⊢[PRAAx] le ((N*((num 16*N)*(unit p+unit q)))*J) (one*(unit p*unit q)) := by
  have clock := add_le_add₂ (mul_le_mul_right (unit q) (precision_paid N J p clockP))
    (mul_le_mul_right (unit p) (precision_paid N J q clockQ))
  have pay : Γ ⊢[PRAAx] le (num 4*((N*((num 16*N)*(unit p+unit q)))*J)) (num 2*(unit p*unit q)) :=
    le_congr (by unfold precision; ipra_ring) (by ipra_ring) clock
  exact Common.mul_cancel_le (by ipra_pos) (le_trans pay (by ipra_le!))

private theorem rescale_small (f : PTm 2) (N J i U V k j p q x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hV : Γ ⊢[PRAAx] le one V)
    (hk : Γ ⊢[PRAAx] le one k) (hj : Γ ⊢[PRAAx] le j one) (high : Γ ⊢[PRAAx] le U (num 16*V))
    (clockP : Γ ⊢[PRAAx] le (precision N J) p) (clockQ : Γ ⊢[PRAAx] le (precision N J) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f N (succ i) (U*k) (V*k) j p x z)
      (thetaSum f N (succ i) U V j q x z) one J := by
  have hD : Γ ⊢[PRAAx] le one (unit p*unit q) := by ipra_pos with [unit_positive p, unit_positive q]
  exact distance_radius_mono _ _ _ _ _ _ hD hJ (rescale_paid N J p q clockP clockQ)
    (theta_rescaling_distance f N (succ i) U V k j p q x z hN hV hk hj high coef)

/-- The width is measured after cross-multiplication, while the sums
are the actual evaluations at their separately encoded times. -/
theorem refined_theta_distance (f : PTm 2) (N J i U V A B W j p q x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le one J) (hV : Γ ⊢[PRAAx] le one V)
    (hB : Γ ⊢[PRAAx] le one B) (hj : Γ ⊢[PRAAx] le j one) (high : Γ ⊢[PRAAx] le A (num 16*B))
    (gap : Γ ⊢[PRAAx] U*B+W ≐ A*V) (width : Γ ⊢[PRAAx] le (mesh N J z*W) (V*B))
    (clockP : Γ ⊢[PRAAx] le (precision N J) p) (clockQ : Γ ⊢[PRAAx] le (precision N J) q)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] distanceBounded (thetaSum f N (succ i) A B j p x z) (thetaSum f N (succ i) U V j q x z)
      (num 3) J := by
  let D := V*B
  let low := thetaSum f N (succ i) U V j q x z
  let top := thetaSum f N (succ i) A B j p x z
  let low' := thetaSum f N (succ i) (U*B) D j p x z
  let top' := thetaSum f N (succ i) (U*B+W) D j p x z
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hV, hB] using [D]
  have topCap : Γ ⊢[PRAAx] le (U*B+W) (num 16*D) :=
    le_congr gap.eqSymm (by dsimp only [D]; ipra_ring) (mul_le_mul_right V high)
  have lowCap : Γ ⊢[PRAAx] le U (num 16*V) := Common.mul_cancel_le hB
    (le_congr (mul_comm _ _) (by dsimp only [D]; ipra_ring) (le_trans (le_add_right (U*B) W) topCap))
  have transport : Γ ⊢[PRAAx] thetaSum f N (succ i) (A*V) (B*V) j p x z ≐ top' := by
    ipra_congr (thetaSum f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl N, .eqRefl (succ i), gap.eqSymm, mul_comm B V, .eqRefl j, .eqRefl p, .eqRefl x,
        .eqRefl z] using [subst_thetaSum]
  have first := distance_symmetric top' top one J hJ
    (distance_congr transport (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (rescale_small f N J i A B V j p p x z hN hJ hB hV hj high clockP clockP coef))
  have last := rescale_small f N J i U V B j p q x z hN hJ hV hB hj lowCap clockP clockQ coef
  let C := N*rowNumerator N W D z p p
  let E := budgetDenominator p p (D*D)
  have hDD : Γ ⊢[PRAAx] le one (D*D) := by ipra_pos with [hD]
  have hE := denominator_positive p p (D*D) hDD
  have paid := variation_paid N J W D z p p hJ hD width clockP clockP
  have middleOrder := comparison_to_cleared _ _ _ _ _ _ (fraction_represents C E hE)
    (fraction_represents one J hJ) paid
  have middle := distance_radius_mono top' low' C E one J hE hJ
    (le_congr (mul_comm _ _) (.eqRefl _) middleOrder)
    (original_theta_panel_variation f N (succ i) (U*B) W D j p p x z hN hD hj topCap
      (mesh_small N J W D z hN hJ width) coef)
  have firstTwo := distance_triangle_same _ _ _ _ _ _ hJ first middle
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same top low' low _ _ J hJ firstTwo last)

#print axioms refined_theta_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelRefinement
