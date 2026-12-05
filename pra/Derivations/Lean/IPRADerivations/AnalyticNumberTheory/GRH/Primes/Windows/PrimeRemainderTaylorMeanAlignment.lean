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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm radius_represents)
open GaussianExponentialReference (dyadic_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower lower_from_representation inverse_bound)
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
open PrimeRemainderRealMeanRows (parameters subst_parameters)
open PrimeRemainderRetainedRealLogDerivative (progressionPrecision subst_progressionPrecision taylorStage subst_taylorStage)
open PrimeRemainderTaylorMeanRows (base_against_progression retained_against_progression rowBody row_at)
open PrimeRemainderTwistOrdinal (table)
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
    Γ ⊢[PRAAx] le (rowClock r q o J b g) (chartClock r q J b g) := by
  let x := clockData r q J b g
  have clocks : Γ ⊢[PRAAx] fstT x ≐ pairT r q := fst_pair _ _
  have chart : Γ ⊢[PRAAx] sndT x ≐ pairT J (pairT b g) := snd_pair _ _
  have rate := (congrSnd chart).eqTrans (snd_pair (Γ := Γ) J (pairT b g))
  have read : Γ ⊢[PRAAx] inst2 clockBody o x ≐ rowClock r q o J b g := by
    simp only [clockBody,inst2,subst_rowClock,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (rowClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [(congrFst clocks).eqTrans (fst_pair r q),(congrSnd clocks).eqTrans (snd_pair r q), .eqRefl o,
      (congrFst chart).eqTrans (fst_pair J _),(congrFst rate).eqTrans (fst_pair b g),
      (congrSnd rate).eqTrans (snd_pair b g)] using [subst_rowClock]
  exact le_congr read (.eqRefl _) (sum_term_le clockBody (x := x) ho)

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
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let G := lt i (sh (succ (count q)))
  let Δ := G :: Γ.map Fm.shift
  let W := windowClock (sh r) (sh q) (sh d) (sh J) (sh b) (sh g)
  let p := reserve (sh r) (sh q)
  let T := entry (table (sh q) (sh d)) i
  have row : Δ ⊢[PRAAx] G := Prf.hyp0
  have hi : Δ ⊢[PRAAx] lt i (succ (count (sh q))) := by
    simpa only [Δ,G,sh,Syn.shift,PTm.subst_succ,subst_count] using row
  have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have hd' : Δ ⊢[PRAAx] Primes.prime (sh d) := (AnalyticNumberTheory.Fermat.prime_shift hd).wk
  have ho' : Δ ⊢[PRAAx] par (sh d) ≐ one := (qc_shift_odd ho).wk
  have hc' : Δ ⊢[PRAAx] gcd (sh q) (sh d) ≐ one := (Gcd.shift_coprime hc).wk
  have hQ : Δ ⊢[PRAAx] le one (sh q*sh d) := Common.one_le_mul _ _ hq'
    (le_trans Common.one_le_two (AnalyticNumberTheory.Mobius.prime_two hd'))
  have live : Δ ⊢[PRAAx] lt T (count (sh q*sh d)) :=
    (PrimeRemainderTwistValidity.twist_table_live (sh q) (sh d) i hq' hd' ho' hc' hi).andE₁
  have ht' : Δ ⊢[PRAAx] le W (sh t) := by
    simpa only [W,sh,Syn.shift,subst_windowClock] using (Order.shift_le ht).wk
  have hk' : Δ ⊢[PRAAx] le W (sh k) := by
    simpa only [W,sh,Syn.shift,subst_windowClock] using (Order.shift_le hk).wk
  have h3' : Δ ⊢[PRAAx] le (sh b+sh g) (num 3*sh b) := by
    simpa only [sh,Syn.shift,PTm.subst_mul,PTm.subst_add,PTm.subst_num] using (Order.shift_le h3).wk
  have payBase : Δ ⊢[PRAAx] le (rowClock p (sh q) i (sh J) (sh b) (sh g)) W :=
    le_trans (chart_clock_at p (sh q) i (sh J) (sh b) (sh g) hi)
      (le_trans (le_add_right _ _) (le_add_right _ _))
  have payTwist : Δ ⊢[PRAAx] le (rowClock p (sh q*sh d) T (sh J) (sh b) (sh g)) W :=
    le_trans (chart_clock_at p (sh q*sh d) T (sh J) (sh b) (sh g) (lt_of_lt_of_le live (le_succ_self _)))
      (le_trans (le_add_left _ _) (le_add_right _ _))
  have a := base_against_progression p (sh t) (sh k) (sh u) (sh q) i (sh J) (sh b) (sh g)
    hq' (Order.shift_one_le hb).wk (Order.shift_one_le hg).wk h3' hi
    (le_trans (le_add_right _ _) (le_trans payBase hk')) (le_trans (le_add_left _ _) (le_trans payBase ht'))
  have b' := retained_against_progression p (sh t) (sh k) (sh q*sh d) T (sh J) (sh b) (sh g)
    hQ (Order.shift_one_le hb).wk (Order.shift_one_le hg).wk h3' live
    (le_trans (le_add_right _ _) (le_trans payTwist hk')) (le_trans (le_add_left _ _) (le_trans payTwist ht'))
  have left := row_at (Γ := Δ) (sh k) (sh u) (sh q) (sh d) (sh J) (sh b) (sh g) i
  have right := PrimeRemainderRealMeanRows.row_at (Γ := Δ) (sh t) (sh u) (sh q) (sh d) (sh J) (sh b) (sh g) i
  have diff := difference_distance _ _ _ _ one one (unit p) (unit_positive _) a b'
  have actual := distance_congr left.eqSymm right.eqSymm (by ipra_ring : Δ ⊢[PRAAx] one+one ≐ two) (.eqRefl _) diff
  simpa only [Δ,G,i,sh,p,Syn.shift,subst_parameters,subst_unit,subst_reserve,PTm.subst_num,PTm.subst_succ,
    PTm.subst_zero,one,two] using actual

private theorem totient_inverse_bound (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (reciprocal (naturalPoint (phi q))) one one := by
  let P := phi q
  let V := naturalPoint P
  have hphi : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have floor : Γ ⊢[PRAAx] lower V one one :=
    lower_from_representation V (radiusNumerator P) one one one (le_refl _) (le_refl _)
      (radius_represents P one (le_refl _))
      (le_congr (by ipra_ring) ((radius_numerator_norm P).eqSymm.eqTrans (by ipra_ring))
        (Common.mul_le_mul hphi hphi))
  exact inverse_bound V one one (le_refl _) (le_refl _) floor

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
  let V := naturalPoint (phi q)
  let p := reserve r q
  let U := unit p
  let P := sum rowBody N (parameters k u q d J b g)
  let Q := sum PrimeRemainderRealMeanRows.rowBody N (parameters t u q d J b g)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have rows := compared_rows r t k u q d J b g hq hd ho hc hb hg h3 ht hk
  have joined : Γ ⊢[PRAAx] distanceBounded P Q (N*two) U := sum_distance _ _ N _ _ two U hU rows
  have delta := difference_distance P Q qone qone (N*two) zero U hU joined (distance_refl_zero qone U hU)
  have scaled := distance_mul_left_one hU (totient_inverse_bound q hq) delta
  have cmp : Γ ⊢[PRAAx] distanceBounded (observation k u q d J b g)
      (PrimeRemainderRealMean.observation t u q d J b g) (two*N) U :=
    distance_congr (qmul_commutative (reciprocal V) (qsub P qone))
      (qmul_commutative (reciprocal V) (qsub Q qone)) (by ipra_ring : Γ ⊢[PRAAx] one*(N*two+zero) ≐ two*N)
      (.eqRefl _) scaled
  exact dyadic_rescale (binary_length_correct (two*N)).andE₁ (le_refl p) cmp

/-- Bridge the actual Taylor fold to the combined Gaussian name,
with independent late principal, retained Taylor, and progression clocks. -/
theorem observation_against_mean_name (r s t k u q d J b g : PTm n)
    (hs : Γ ⊢[PRAAx] PrimeRemainderRealMeanName.source q d J b g)
    (hS : Γ ⊢[PRAAx] le (succ r) s)
    (ht : Γ ⊢[PRAAx] le (windowClock (succ r) q d J b g) t)
    (hk : Γ ⊢[PRAAx] le (windowClock (succ r) q d J b g) k)
    (hu : Γ ⊢[PRAAx] le (quotientClock (PrimeRemainderRealMean.rowPrecision (succ r) q) q J (b+g) b) u) :
    Γ ⊢[PRAAx] distanceBounded (observation k u q d J b g)
      (ap2 PrimeRemainderRealMeanName.nameF s (PrimeRemainderRealMeanName.data q d J b g)) one (unit r) := by
  have hC := hs.andE₁
  have first := observation_against_progression (succ r) t k u q d J b g hC.andE₁ hC.andE₂.andE₁
    hC.andE₂.andE₂.andE₁ hC.andE₂.andE₂.andE₂ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁
    hs.andE₂.andE₂.andE₂.andE₁ ht hk
  have second := PrimeRemainderRealMeanName.observation_against_name (succ r) s t u q d J b g hs hS
    (le_trans (le_add_left _ _) ht) hu
  have hU := unit_positive (Γ := Γ) (succ r)
  have e : Γ ⊢[PRAAx] (one+one)*unit r ≐ one*unit (succ r) :=
    (by ipra_ring : Γ ⊢[PRAAx] (one+one)*unit r ≐ unit r*two).eqTrans
      ((pw_succ two r).eqSymm.eqTrans (one_mul _).eqSymm)
  exact distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r)
    (le_of_eq_add (d := zero) (e.eqSymm.eqTrans (add_zero _).eqSymm))
    (distance_triangle_same _ _ _ _ _ _ hU first second)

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
  let R := GaussianRootSchedule.binaryLength (PrimeRemainderCenteredName.loss a)
  let S := GaussianFastValueCut.exponent (PrimeRemainderCenteredName.loss a) s
  have hpS : Γ ⊢[PRAAx] le (succ p) S := by
    change Γ ⊢[PRAAx] le (succ (r+R)) (s+(R+two))
    exact le_trans (le_of_eq_add (d := one) (by ipra_ring : Γ ⊢[PRAAx] r+(R+two) ≐ succ (r+R)+one))
      (add_le_add_right (R+two) hrs)
  have mean := observation_against_mean_name p S t k u q d J (PrimeRemainderCenteredName.cube a) g hs hpS ht hk hu
  have cn := PrimeRemainderCenterName.observation_against_name p S c q d J hs.andE₁
    (le_trans (le_succ_self p) hpS) hc
  exact PrimeRemainderCenteredName.against_components r s q d J a g _ _ ha hs.andE₂.andE₂.andE₁ mean cn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTaylorMeanAlignment
