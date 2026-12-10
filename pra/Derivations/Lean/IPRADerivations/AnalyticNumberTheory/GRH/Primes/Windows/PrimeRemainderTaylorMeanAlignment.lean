import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTaylorMeanRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMeanName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredName

/-! The complete original finite Taylor character fold agrees with
the normalized strict-right progression mean. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTaylorMeanAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm radius_represents)
open GaussianExponentialReference (dyadic_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower_from_representation inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderPrincipalRealLogDerivative (quotientClock)
open PrimeRemainderRealMeanRows (parameters)
open PrimeRemainderRetainedRealLogDerivative (progressionPrecision subst_progressionPrecision taylorStage subst_taylorStage)
open PrimeRemainderTaylorMeanRows (base_against_progression retained_against_progression rowBody row_at)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowClock (r q o J b g : PTm n) : PTm n :=
  taylorStage r q o J (b+g) b+progressionPrecision r q o (b+g) b

ipra_subst rowClock [subst_taylorStage,subst_progressionPrecision]

private def clockData (r q J b g : PTm n) : PTm n := pairT (pairT r q) (pairT J (pairT b g))

ipra_subst clockData [subst_pairT]

private def clockBody : PTm 2 :=
  let x := var 1
  let clocks := fstT x
  let chart := sndT x
  let rate := sndT chart
  rowClock (fstT clocks) (sndT clocks) (var 0) (fstT chart) (fstT rate) (sndT rate)

private def chartClock (r q J b g : PTm n) : PTm n :=
  ap2 (sumF clockBody) (succ (count q)) (clockData r q J b g)

ipra_subst chartClock [subst_ap2,subst_clockData,subst_count,PTm.subst_succ]

private theorem chart_clock_at (r q o J b g : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] le (rowClock r q o J b g) (chartClock r q J b g) :=
  le_congr (by ipra_eval [clockBody, clockData]) (.eqRefl _) (sum_term_le clockBody (x := clockData r q J b g) ho)

private def reserve (r q : PTm n) : PTm n := r+binaryLength (two*succ (count q))

ipra_subst reserve [subst_binaryLength,subst_count,PTm.subst_succ,PTm.subst_mul,two,one,PTm.subst_zero]

/-- One bound pays both original moduli and every needed ordinal.
The chart stage and progression index are still chosen independently. -/
def windowClock (r q d J b g : PTm n) : PTm n :=
  chartClock (reserve r q) q J b g+chartClock (reserve r q) (q*d) J b g+
    PrimeRemainderRealMean.rowPrecision r q

private theorem subst_mean_precision {m : ℕ} (σ : Fin n → PTm m) (r q : PTm n) :
    Syn.subst σ (PrimeRemainderRealMean.rowPrecision r q) =
      PrimeRemainderRealMean.rowPrecision (Syn.subst σ r) (Syn.subst σ q) := by
  simp only [PrimeRemainderRealMean.rowPrecision,subst_binaryLength,subst_count,PTm.subst_add,
    PTm.subst_mul,PTm.subst_num,PTm.subst_succ]

ipra_subst windowClock [subst_mean_precision,subst_chartClock,subst_reserve]

private theorem compared_rows (r t k u q d J b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (h3 : Γ ⊢[PRAAx] le (b+g) (num 3*b))
    (ht : Γ ⊢[PRAAx] le (windowClock r q d J b g) t)
    (hk : Γ ⊢[PRAAx] le (windowClock r q d J b g) k) :
    Γ ⊢[PRAAx] termsDistance rowBody PrimeRemainderRealMeanRows.rowBody (succ (count q))
      (parameters k u q d J b g) (parameters t u q d J b g) two (unit (reserve r q)) := by
  ipra_enter [hi] with [hq, hd, ho, hb, hg, h3, ht, hk]
    using [par, AnalyticNumberTheory.Fermat.subst_prime]
  have hQ := Common.one_le_mul _ _ hq (le_trans Common.one_le_two (AnalyticNumberTheory.Mobius.prime_two hd))
  have live := (PrimeRemainderTwistValidity.twist_table_live _ _ (var 0) hq hd ho (Gcd.shift_coprime hc).wk hi).andE₁
  refine distance_congr (row_at _ _ _ _ _ _ _ (var 0)).eqSymm
    (PrimeRemainderRealMeanRows.row_at _ _ _ _ _ _ _ (var 0)).eqSymm
    (?_ : _ ⊢[PRAAx] one+one ≐ two) (.eqRefl _)
    (difference_distance _ _ _ _ one one _ (unit_positive _)
      (base_against_progression _ _ _ _ _ (var 0) _ _ _ hq hb hg h3 hi
        (le_trans (le_add_right _ _) (le_trans (chart_clock_at _ _ (var 0) _ _ _ hi)
          (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) hk)))
        (le_trans (le_add_left _ _) (le_trans (chart_clock_at _ _ (var 0) _ _ _ hi)
          (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) ht))))
      (retained_against_progression _ _ _ _ _ _ _ _ hQ hb hg h3 live
        (le_trans (le_add_right _ _) (le_trans (chart_clock_at _ _ _ _ _ _ (lt_of_lt_of_le live (le_succ_self _)))
          (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) hk)))
        (le_trans (le_add_left _ _) (le_trans (chart_clock_at _ _ _ _ _ _ (lt_of_lt_of_le live (le_succ_self _)))
          (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) ht)))))
  · ipra_ring

private theorem totient_inverse_bound (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (reciprocal (naturalPoint (phi q))) one one :=
  have hphi := Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  inverse_bound _ one one (le_refl _) (le_refl _)
    (lower_from_representation _ (radiusNumerator (phi q)) one one one (le_refl _) (le_refl _)
      (radius_represents _ one (le_refl _))
      (le_congr (by ipra_ring) ((radius_numerator_norm _).eqSymm.eqTrans (by ipra_ring)) (Common.mul_le_mul hphi hphi)))

/-- The entire original Taylor evaluator fold at one physical argument. -/
def observation (k u q d J b g : PTm n) : PTm n :=
  quotient (qsub (sum rowBody (succ (count q)) (parameters k u q d J b g)) qone) (naturalPoint (phi q))

theorem observation_against_progression (r t k u q d J b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (h3 : Γ ⊢[PRAAx] le (b+g) (num 3*b))
    (ht : Γ ⊢[PRAAx] le (windowClock r q d J b g) t)
    (hk : Γ ⊢[PRAAx] le (windowClock r q d J b g) k) :
    Γ ⊢[PRAAx] distanceBounded (observation k u q d J b g)
      (PrimeRemainderRealMean.observation t u q d J b g) one (unit r) := by
  let N := succ (count q)
  have hU := unit_positive (Γ := Γ) (reserve r q)
  exact dyadic_rescale (binary_length_correct (two*N)).andE₁ (le_refl _)
    (distance_congr (qmul_commutative (reciprocal (naturalPoint (phi q))) _)
      (qmul_commutative (reciprocal (naturalPoint (phi q))) _) (by ipra_ring : Γ ⊢[PRAAx] one*(N*two+zero) ≐ two*N)
      (.eqRefl _)
      (distance_mul_left_one hU (totient_inverse_bound q hq)
        (difference_distance _ _ qone qone (N*two) zero _ hU
          (sum_distance _ _ N _ _ two _ hU (compared_rows r t k u q d J b g hq hd ho hc hb hg h3 ht hk))
          (distance_refl_zero qone _ hU))))

/-- Bridge the actual Taylor fold to the combined Gaussian name,
with independent late principal, retained Taylor, and progression clocks. -/
theorem observation_against_mean_name (r s t k u q d J b g : PTm n)
    (hs : Γ ⊢[PRAAx] PrimeRemainderRealMeanName.source q d J b g)
    (hS : Γ ⊢[PRAAx] le (succ r) s)
    (ht : Γ ⊢[PRAAx] le (windowClock (succ r) q d J b g) t)
    (hk : Γ ⊢[PRAAx] le (windowClock (succ r) q d J b g) k)
    (hu : Γ ⊢[PRAAx] le (quotientClock (PrimeRemainderRealMean.rowPrecision (succ r) q) q J (b+g) b) u) :
    Γ ⊢[PRAAx] distanceBounded (observation k u q d J b g)
      (ap2 PrimeRemainderRealMeanName.nameF s (PrimeRemainderRealMeanName.data q d J b g)) one (unit r) :=
  have hC := hs.andE₁
  have hU := unit_positive (Γ := Γ) (succ r)
  distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r)
    (le_of_eq_add (d := zero) (((by ipra_ring : Γ ⊢[PRAAx] (one+one)*unit r ≐ unit r*two).eqTrans
      ((pw_succ two r).eqSymm.eqTrans (one_mul _).eqSymm)).eqSymm.eqTrans (add_zero _).eqSymm))
    (distance_triangle_same _ _ _ _ _ _ hU
      (observation_against_progression (succ r) t k u q d J b g hC.andE₁ hC.andE₂.andE₁
        hC.andE₂.andE₂.andE₁ hC.andE₂.andE₂.andE₂ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁
        hs.andE₂.andE₂.andE₂.andE₁ ht hk)
      (PrimeRemainderRealMeanName.observation_against_name (succ r) s t u q d J b g hs hS
        (le_trans (le_add_left _ _) ht) hu))

/-- The actual finite Taylor fold and independently sampled point-one
center produce the same centered value at every admissible cubic node. -/
theorem centered_observation_against_name (r s t k u c q d J a g : PTm n)
    (ha : Γ ⊢[PRAAx] le one a)
    (hs : Γ ⊢[PRAAx] PrimeRemainderRealMeanName.source q d J (PrimeRemainderCenteredName.cube a) g)
    (hrs : Γ ⊢[PRAAx] le r s)
    (ht : Γ ⊢[PRAAx] le (windowClock (succ (PrimeRemainderCenteredName.observationPrecision r a))
      q d J (PrimeRemainderCenteredName.cube a) g) t)
    (hk : Γ ⊢[PRAAx] le (windowClock (succ (PrimeRemainderCenteredName.observationPrecision r a))
      q d J (PrimeRemainderCenteredName.cube a) g) k)
    (hu : Γ ⊢[PRAAx] le (quotientClock
      (PrimeRemainderRealMean.rowPrecision (succ (PrimeRemainderCenteredName.observationPrecision r a)) q)
        q J (PrimeRemainderCenteredName.cube a+g) (PrimeRemainderCenteredName.cube a)) u)
    (hc : Γ ⊢[PRAAx] le (PrimeRemainderCenterCofinality.centerClock
      (PrimeRemainderCenteredName.observationPrecision r a) q J) c) :
    Γ ⊢[PRAAx] distanceBounded
      (PrimeRemainderCenteredTransform.transform (observation k u q d J (PrimeRemainderCenteredName.cube a) g)
        (PrimeRemainderCenterObservation.center c q d J (PrimeRemainderTwistOrdinal.table q d))
        (PrimeRemainderCenteredTransform.rateAt a g))
      (ap2 PrimeRemainderCenteredName.nameF s (PrimeRemainderCenteredName.nodeNameData q d J a g))
      one (unit r) := by
  let p := PrimeRemainderCenteredName.observationPrecision r a
  have hpS := le_trans (le_of_eq_add (d := one) (by dsimp only [p, PrimeRemainderCenteredName.observationPrecision]; ipra_ring : Γ ⊢[PRAAx] r+(GaussianRootSchedule.binaryLength (PrimeRemainderCenteredName.loss a)+two) ≐ succ p+one))
    (add_le_add_right _ hrs)
  exact PrimeRemainderCenteredName.against_components r s q d J a g _ _ ha hs.andE₂.andE₂.andE₁
    (observation_against_mean_name p _ t k u q d J (PrimeRemainderCenteredName.cube a) g hs hpS ht hk hu)
    (PrimeRemainderCenterName.observation_against_name p _ c q d J hs.andE₁ (le_trans (le_succ_self p) hpS) hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTaylorMeanAlignment
