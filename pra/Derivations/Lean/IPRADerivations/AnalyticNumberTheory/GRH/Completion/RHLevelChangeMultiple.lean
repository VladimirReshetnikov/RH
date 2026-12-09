import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelChangeSmall
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiPower
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The stored principal tables of two levels with the same prime divisors, for `Re s ≥ 1/2`

Notation of `RHLevelChangeValue`: `principalValue q J k z` is the value at the chart point `z` of
the stored table of `G_q(s) = (s - 1)·L(s, χ₀ mod q)` at the stage `k`, and
`R_q(X) = rawCorrected X q …` is the pole-corrected prefix of the level `q` at the cutoff `X`.

Let `m ≥ 1` divide a power of `r` (`m ∣ r^t`), so that `r` and `r·m` have the same prime divisors
and `G_{rm} = G_r`. The coprimality bits and the densities `φ(q)/q` of the two levels agree
(`PhiPower.pow_point`, `PhiPower.phi_mul_pow_at`), hence:

* `head_multiple`, `mean_multiple`, `corrected_multiple`: `R_{rm}(X) = R_r(X)` exactly, at every
  cutoff, sample and clock.
* `value_multiple_step`: at `z = centeredQuery J a b u v den` with `Re s ≥ 1/2`,

      `|P_{rm}(z) - P_r(z)| ≤ cost(rm, J)/2^k' + (cost(r, J) + 1)/2^k`,

  `k = prescribedStage r J L`, `k' = prescribedStage (r·m) J L`. The two tables are different
  terms (their lengths, cutoffs and precisions depend on the level); they are compared through
  the common prefix at the cutoff `m·X`, `X = r·4^T`, and one band `[X, mX]` of the level `r`.
* `node_small_multiple`: at a node `z = chartPoint (vertexCenter J S H j) w` with
  `1/2 ≤ Re s ≤ 1`, `|P_r(z)| ≤ N/D` gives `|P_{rm}(z)| ≤ multipleError/stepScale + N/D`.

Together with `RHLevelChangeSmall.node_small_step` (one more prime) this passes a small value of
the table of the level 1 at a node to every level whose prime factorisation is given: e.g. for
`18480 = 2310·8`, five prime steps `1 → 2 → 6 → 30 → 210 → 2310` and one step `m = 8 ∣ 2310^3`.

Not proved here: nothing is assumed beyond the displayed hypotheses. The composition along a
chain of primes of a level given only as a term (induction along its prime chain) is not carried
out; each step is stated separately, with its own accuracy.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangeMultiple

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiPower (phi_mul_pow_at pow_point)
open CountedDiskPrincipalBoundaryCoordinates (chart_readback imaginaryNegative imaginaryPositive
  realNumerator)
open CountedDiskPrincipalSplitChart (reportSplitStage source_value)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReconstructionRoots (norm_from_distance)
open GaussianRootSchedule (binaryLength)
open GeneratedVertexNormSamples (principalValue)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalPrescribedCofinalComparison (against_prescribed_half cost phaseFloor shell weightFloor)
open PrincipalRegularizedBandSchedule (band_at_later phaseClock)
open PrincipalRegularizedCofinalTail (cutoff_monotone subst_rawCorrected)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (mean)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open RHLevelChangeSmall (node_guards stepScale step_scale_positive)
open RHLevelChangeValue (bandCost bandLength depth pay_at shell_cutoff_floor slack stepCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The corrected prefixes of the two levels agree -/

section Same

variable (r m t : PTm n)

/-- The literal prefixes of the levels `r·m` and `r` agree when `m ∣ r^t`. -/
theorem head_multiple (H K p a b tp tn den : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hm : Γ ⊢[PRAAx] le one m) (hdiv : Γ ⊢[PRAAx] dvd m (pw r t)) :
    Γ ⊢[PRAAx] rawHead H (r*m) K p a b tp tn den ≐ rawHead H r K p a b tp tn den := by
  let sh (x : PTm n) := Syn.shift x
  apply GaussianRationalFiniteSum.sum_congr_bounded CorrectedCharacterWeightedTail.body
    CorrectedCharacterWeightedTail.body H
    (PrincipalPrimePrefix.data (r*m) K p a b tp tn den) (PrincipalPrimePrefix.data r K p a b tp tn den)
  refine .allI (.impI ?_)
  have hrs : lt (var 0) (sh H) :: Γ.map Fm.shift ⊢[PRAAx] le one (sh r) := (Order.shift_one_le hr).wk
  have hms : lt (var 0) (sh H) :: Γ.map Fm.shift ⊢[PRAAx] le one (sh m) := (Order.shift_one_le hm).wk
  have hd₀ : Γ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift m) (pw (Syn.shift r) (Syn.shift t)) := by
    simpa only [Syn.shift, subst_ap2] using Gcd.shift_dvd hdiv
  have hds : lt (var 0) (sh H) :: Γ.map Fm.shift ⊢[PRAAx] dvd (sh m) (pw (sh r) (sh t)) := hd₀.wk
  have bit := pow_point (Common.pos_of_one_le hrs) (Common.pos_of_one_le hms) hds (succ (var 0))
  simpa only [sh,Syn.shift,PrincipalPrimePrefix.subst_data,PTm.subst_mul] using
    (PrincipalPrimePrefix.row_at (sh r*sh m) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den)
      (var 0) (positive_product _ _ hrs hms)).eqTrans
      ((qmul_congr (radius_congr bit (.eqRefl one)) (.eqRefl _)).eqTrans
        (PrincipalPrimePrefix.row_at (sh r) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den)
          (var 0) hrs).eqSymm)

/-- The densities of the units of the levels `r·m` and `r` agree when `m ∣ r^t`. -/
theorem mean_multiple (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m)
    (hdiv : Γ ⊢[PRAAx] dvd m (pw r t)) : Γ ⊢[PRAAx] mean (r*m) ≐ mean r :=
  (radius_congr ((phi_mul_pow_at (Common.pos_of_one_le hr) (Common.pos_of_one_le hm) hdiv).eqTrans
    (mul_comm _ _)) (.eqRefl _)).eqTrans (radius_rescale _ r m hr hm)

/-- **The pole-corrected prefixes of the levels `r·m` and `r` agree** at every cutoff. -/
theorem corrected_multiple (H K p a b tp tn den A z : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hm : Γ ⊢[PRAAx] le one m) (hdiv : Γ ⊢[PRAAx] dvd m (pw r t)) :
    Γ ⊢[PRAAx] rawCorrected H (r*m) K p a b tp tn den A z ≐ rawCorrected H r K p a b tp tn den A z := by
  have head := head_multiple r m t H K p a b tp tn den hr hm hdiv
  exact qadd_congr (qadd_congr (qmul_congr (.eqRefl _) head) (qmul_congr (.eqRefl _) head))
    (qmul_congr (mean_multiple r m t hr hm hdiv) (.eqRefl _))

end Same

/-! ### The two stored tables -/

/-- The numerator of the accuracy of the comparison of the levels `r·m` and `r`. -/
def multipleError (r m J L : PTm n) : PTm n :=
  cost (r*m) J*unit (prescribedStage r J L)+(one+cost r J)*unit (prescribedStage (r*m) J L)

/-- The phase clock of the comparison. -/
def phaseFloorMultiple (r m J L a b u v den : PTm n) : PTm n :=
  phaseFloor r J L (shell (r*m) J L+slack r m J L) a b u v den+
    (phaseFloor (r*m) J L (shell r J L+slack r m J L) a b u v den+
      phaseClock (stepCutoff r m J L) (r*bandLength r m J L) a b u v den (anchor J) two
        (depth r m J L))

/-- The weight clock of the comparison. -/
def weightFloorMultiple (r m J L p b : PTm n) : PTm n :=
  weightFloor r J L p b+(weightFloor (r*m) J L p b+rawClock p b)

/-- **The stored tables of the levels `r·m` and `r` agree at the points with `Re s ≥ 1/2`**, up
to their accuracies. See the module documentation. -/
theorem value_multiple_step (r m t J L a b u v den : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m) (hdiv : Γ ⊢[PRAAx] dvd m (pw r t))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4)) :
    Γ ⊢[PRAAx] distanceBounded
      (principalValue (r*m) J (prescribedStage (r*m) J L) (centeredQuery J a b u v den))
      (principalValue r J (prescribedStage r J L) (centeredQuery J a b u v den))
      (multipleError r m J L) (stepScale r m J L) := by
  let z := centeredQuery J a b u v den
  let k := prescribedStage r J L
  let k' := prescribedStage (r*m) J L
  let p := phaseFloorMultiple r m J L a b u v den
  let K := weightFloorMultiple r m J L p b
  let A := anchor J
  let C := monus A one+A
  let e := monus m one
  let sh := shell r J L
  let sh' := shell (r*m) J L
  let s := slack r m J L
  let T := depth r m J L
  let X := stepCutoff r m J L
  let Lb := bandLength r m J L
  let R₁ := rawCorrected (m*X) r K p a b u v den A z
  let R₀ := rawCorrected X r K p a b u v den A z
  let P := principalValue r J k z
  have hrm : Γ ⊢[PRAAx] le one (r*m) := positive_product _ _ hr hm
  have hme : Γ ⊢[PRAAx] m ≐ one+e := eq_add_of_le hm
  have hA := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  have hk := unit_positive (Γ := Γ) k
  have hk' := unit_positive (Γ := Γ) k'
  have hzA := PrincipalTaylorCommonCutoff.report_integral_radius_at 3 J z hz
  have hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one :=
    bounded_sum_one (radius_bounded _ one (le_refl _)) hzA
  have shT : Γ ⊢[PRAAx] le sh T := le_add_right _ _
  have floorX : Γ ⊢[PRAAx] le (num 10*A) X :=
    le_trans (shell_cutoff_floor r J L hr) (cutoff_monotone r two shT)
  have hAX : Γ ⊢[PRAAx] le A X := le_trans (by ipra_le 9*sl (zero_le A)) floorX
  have hUT : Γ ⊢[PRAAx] le (unit (two*T)) X :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*T)) hr)
  -- the clocks
  have p1 : Γ ⊢[PRAAx] le (phaseFloor r J L (sh'+s) a b u v den) p := le_add_right _ _
  have p2 : Γ ⊢[PRAAx] le (phaseFloor (r*m) J L (sh+s) a b u v den) p :=
    le_trans (le_add_right _ _) (le_add_left _ _)
  have p3 : Γ ⊢[PRAAx] le (phaseClock X (r*Lb) a b u v den A two T) p :=
    le_trans (le_add_left _ _) (le_add_left _ _)
  have K1 : Γ ⊢[PRAAx] le (weightFloor r J L p b) K := le_add_right _ _
  have K2 : Γ ⊢[PRAAx] le (weightFloor (r*m) J L p b) K :=
    le_trans (le_add_right _ _) (le_add_left _ _)
  have K3 : Γ ⊢[PRAAx] le (rawClock p b) K := le_trans (le_add_left _ _) (le_add_left _ _)
  -- the level `r` at the cutoff `X`
  have d2 : Γ ⊢[PRAAx] distanceBounded R₀ P (cost r J) (unit k) :=
    against_prescribed_half r J L (sh'+s) K p a b u v den hr hL hb hden ha hPhase hCoord hz p1 K1
  -- the level `r·m` at the cutoff `m·X`
  have cmp' := against_prescribed_half (r*m) J L (sh+s) K p a b u v den hrm hL hb hden ha hPhase
    hCoord hz p2 K2
  have eT : Γ ⊢[PRAAx] unit (two*(sh'+(sh+s))) ≐ unit (two*(sh+(sh'+s))) :=
    congrAp2 powF (by ipra_ring) (.eqRefl two)
  have eLen : Γ ⊢[PRAAx] PrincipalPrescribedCofinalComparison.length (r*m) J L (sh+s) ≐ m*X :=
    (congrMul (.eqRefl (r*m)) eT).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] (r*m)*unit (two*(sh+(sh'+s))) ≐ m*(r*unit (two*(sh+(sh'+s)))))
  have read' : Γ ⊢[PRAAx]
      rawCorrected (PrincipalPrescribedCofinalComparison.length (r*m) J L (sh+s)) (r*m) K p a b u v
        den A z ≐ rawCorrected (m*X) (r*m) K p a b u v den A z := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : PTm 11) with [eLen,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _] using [subst_rawCorrected]
  have same : Γ ⊢[PRAAx] rawCorrected (m*X) (r*m) K p a b u v den A z ≐ R₁ :=
    corrected_multiple r m t (m*X) K p a b u v den A z hr hm hdiv
  have d1 : Γ ⊢[PRAAx] distanceBounded (principalValue (r*m) J k' z) R₁ (cost (r*m) J) (unit k') :=
    distance_symmetric _ _ _ _ hk'
      (distance_congr (read'.eqTrans same) (.eqRefl _) (.eqRefl _) (.eqRefl _) cmp')
  -- the band from `X` to `m·X` at the level `r`
  have hLb : Γ ⊢[PRAAx] le (r*(e*unit (two*T))) ((e*r)*unit (two*T)) :=
    le_of_eq_add (d := zero) (by ipra_ring)
  have band := band_at_later r X Lb K p a b u v den A two T (e*r) A z C A hr hb ha hden hPhase hAX
    hUT hLb hC floorX hCoord hA (.eqRefl _) p3 K3
  have eBand₀ : Γ ⊢[PRAAx] r*unit (two*T)+r*(e*unit (two*T)) ≐ (one+e)*(r*unit (two*T)) := by
    ipra_ring
  have eBand : Γ ⊢[PRAAx] X+r*Lb ≐ m*X := eBand₀.eqTrans (congrMul hme.eqSymm (.eqRefl _))
  have readB : Γ ⊢[PRAAx] rawCorrected (X+r*Lb) r K p a b u v den A z ≐ R₁ := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : PTm 11) with [eBand,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _] using [subst_rawCorrected]
  have d3 : Γ ⊢[PRAAx] distanceBounded R₁ R₀ (bandCost r m J) (unit T) :=
    distance_congr readB (.eqRefl _) (.eqRefl _) (.eqRefl _) band
  have sT : Γ ⊢[PRAAx] le (k+binaryLength (bandCost r m J)) T :=
    le_trans (le_add_left _ _) (le_add_left _ _)
  have d3' : Γ ⊢[PRAAx] distanceBounded R₁ R₀ one (unit k) :=
    distance_radius_mono _ _ _ _ one (unit k) (unit_positive T) hk (pay_at _ k T sT) d3
  have d32 : Γ ⊢[PRAAx] distanceBounded R₁ P (one+cost r J) (unit k) :=
    distance_triangle_same R₁ R₀ P one (cost r J) (unit k) hk d3' d2
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hk' hk d1 d32

/-! ### The nodes of the report scan -/

/-- **A small value at a node passes to the level `r·m`** when `m ∣ r^t`. -/
theorem node_small_multiple (J S H j w r m t L N D : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m) (hdiv : Γ ⊢[PRAAx] dvd m (pw r t))
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hw : Γ ⊢[PRAAx] bounded w one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) w))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) w))
      (rawDen (chartPoint (vertexCenter J S H j) w)))
    (hD : Γ ⊢[PRAAx] le one D)
    (small : Γ ⊢[PRAAx] bounded (evaluate (source r J (succ (reportSplitStage r J L)))
      (chartPoint (vertexCenter J S H j) w)) N D) :
    Γ ⊢[PRAAx] bounded (evaluate (source (r*m) J (succ (reportSplitStage (r*m) J L)))
      (chartPoint (vertexCenter J S H j) w))
      (multipleError r m J L*D+N*stepScale r m J L) (stepScale r m J L*D) := by
  let z := chartPoint (vertexCenter J S H j) w
  let E := rawDen z
  let a := realNumerator (anchor J) z
  let tp := imaginaryPositive z
  let tn := imaginaryNegative z
  have read := chart_readback J S H j w hS hH hj hw
  have g := node_guards J S H j w hS hH hj hw hhalf hab
  have query : Γ ⊢[PRAAx] centeredQuery J a E tp tn E ≐ z := read.andE₂.andE₂
  have step := value_multiple_step r m t J L a E tp tn E hr hm hdiv hL read.andE₁ read.andE₁ hhalf
    g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂
  have e' := source_value (Γ := Γ) (r*m) J L (centeredQuery J a E tp tn E)
  have e := source_value (Γ := Γ) r J L (centeredQuery J a E tp tn E)
  have step' := distance_congr e'.eqSymm e.eqSymm (.eqRefl _) (.eqRefl _) step
  have small' := bound_congr (evaluate_congr (.eqRefl _) query.eqSymm) (.eqRefl _) (.eqRefl _) small
  have res := norm_from_distance _ _ _ _ _ _ (step_scale_positive r m J L) hD step' small'
  exact bound_congr (evaluate_congr (.eqRefl _) query) (.eqRefl _) (.eqRefl _) res

#print axioms corrected_multiple
#print axioms value_multiple_step
#print axioms node_small_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangeMultiple
