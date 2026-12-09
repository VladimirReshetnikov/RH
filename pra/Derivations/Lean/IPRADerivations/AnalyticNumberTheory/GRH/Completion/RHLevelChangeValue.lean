import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelChangePrimeStep
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimeFactorTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedCofinalComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedBandSchedule
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The Euler relation between the stored principal tables of two levels, for `Re s ≥ 1/2`

Notation. `principalValue q J k z` is the value at the chart point `z` (`s = A_J + z`,
`A_J = anchor J`) of the stored Taylor table of `G_q(s) = (s - 1)·L(s, χ₀ mod q)` at the stage `k`
(`CountedDiskPrincipalSplitChart.source_value`: it is the value of
`PrincipalTaylorSplit.source q J (reportSplitStage q J L + 1)` for `k = prescribedStage q J L`).
The point is `z = centeredQuery J a b u v den`, the chart point of `s = a/b + i(u - v)/den`.

For a prime `d ∤ q` the exact functions satisfy `G_{qd}(s) = (1 - d^(-s))·G_q(s)` everywhere. This
module derives the corresponding relation between the two stored tables at every point with
`Re s ≥ 1/2` (`b ≤ 2a`) of the report disk, left of the line one included:

* `value_prime_step`: with `k = prescribedStage q J L`, `k' = prescribedStage (q·d) J L` and
  `U = unitDirichletRow q K p d a b u v den` (the sampled `d^(-s)` at the clocks `K`, `p`),

      `|P_{qd}(z) - (P_q(z) - U·P_q(z))| ≤ cost(qd, J)/2^k' + (4·cost(q, J) + 2)/2^k`,

  for every phase clock `p ≥ phaseFloorStep q d J L a b u v den` and weight clock
  `K ≥ weightFloorStep q d J L p a b u v den` (explicit terms).

The route is through the pole-corrected Dirichlet prefixes, which describe both tables on
`Re s ≥ 1/2` (`PrincipalPrescribedCofinalComparison.against_prescribed_half`): with
`X = stepCutoff q d J L = q·4^T`,

    P_{qd}(z) ≈ R_{qd}(dX)                       (level `qd`, its own cofinal family `qd·4^T`)
             ≈ R_q(dX) - U·R_q(X)                (`RHLevelChangePrimeStep.corrected_prime_step`)
             ≈ R_q(X) - U·R_q(X)                 (one band `[X, dX]`, `band_at_later`)
             ≈ P_q(z) - U·P_q(z)                 (level `q`, cofinal family `q·4^T`).

The depth `T` is chosen so that `X` and `dX` belong to the cofinal families of both levels and
the band error is at most `2^-k`; the clocks pay the sampling error `2^-k`.

* `shell_cutoff_floor`: `10·A_J ≤ q·4^(shell q J L)`.
* `row_bound`: `|U| ≤ 3`.

Not proved here: nothing is assumed beyond the displayed hypotheses (the three bounds on the
point are those of `against_prescribed_half`). The accuracy is that of the two stored tables,
`cost/2^k`; no relation between the derivatives of the two tables is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangeValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open ChangedLevelPrimeWeightClock (weightClockFor)
open ComplexQuarticVariation (weighted_phase_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalPrescribedCofinalComparison (against_prescribed_half cost phaseFloor shell weightFloor)
open PrincipalRawWeightDefect (defectCost)
open PrincipalRegularizedBandSchedule (band_at_later phaseClock)
open PrincipalRegularizedCofinalTail (cutoff cutoff_monotone subst_rawCorrected)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorPrescribedBudget (prescribedStage prescribed_stage_eq)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuarticTaylorBudgets (termCountFor)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterPrunedSampling (shortCutoff)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open RHLevelChangePrimeStep (corrected_prime_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Auxiliary facts -/

/-- `x/2^P ≤ 1/2^k` once `k + binaryLength x ≤ P`. -/
theorem pay_at (x k P : PTm n) (h : Γ ⊢[PRAAx] le (k+binaryLength x) P) :
    Γ ⊢[PRAAx] le (x*unit k) (one*unit P) :=
  le_congr (mul_comm _ _) (one_mul _).eqSymm (le_trans
    (le_congr (.eqRefl _) (pw_add two k (binaryLength x)).eqSymm
      (mul_le_mul_left (unit k) (binary_length_correct x).andE₁)) (unit_monotone h))

/-- The first cutoff of the cofinal family of the level `q` is at least `10·A_J`. -/
theorem shell_cutoff_floor (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 10*anchor J) (cutoff q two (shell q J L)) := by
  let A := anchor J; let k := prescribedStage q J L; let s := workingPrecision q J k
  let t := shell q J L; let m := PrincipalTaylorPrescribedBudget.majorantBits q J
  have caps := PrincipalTaylorPrescribedBudget.majorant_caps q J hq
  have ten : Γ ⊢[PRAAx] le (num 10) (unit m) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 10) (num 16))
      (le_congr (pw_numeral 2 4) (.eqRefl _) (unit_monotone (by ipra_le! with [caps.andE₁])))
  have st : Γ ⊢[PRAAx] le s t := by
    change Γ ⊢[PRAAx] le s (num 5*(s+binaryLength (termCountFor q J k)))
    ipra_le!
  have mk : Γ ⊢[PRAAx] le (m+m) k := le_congr (.eqRefl _) (prescribed_stage_eq q J L).eqSymm (by
    change Γ ⊢[PRAAx] le (m+m) (m*(num 13+num 11*binaryLength (num 128*L))+num 4)
    ipra_le!)
  exact le_trans (le_congr (.eqRefl _) (pw_add two m m).eqSymm
      (le_trans (mul_le_mul_right A ten) (mul_le_mul_left (unit m) caps.andE₂.andE₁)))
    (le_trans (unit_monotone (le_trans mk (le_trans (le_add_right _ _)
        (le_trans st (by ipra_le!)))))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq)))

/-- The sampled `d^(-s)` has norm at most three. -/
theorem row_bound (q K p d a b u v den : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hn : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (unitDirichletRow q K p d a b u v den) (num 3) one :=
  bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one
    (bounded_radius_mono_one (Γ := Γ) (Common.eqb_le_one (gcd d q) one)
      (radius_bounded _ _ (le_refl one)))
    (bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (mul_le_mul_left (num 3) (rw_le K a b d)))
      (weighted_phase_bound K p a b u v den d (.andI hd hn))))

/-! ### The cutoff and the clocks of one step -/

/-- The numerator of the error of the band `[X, dX]` at the level `q`. -/
def bandCost (q d J : PTm n) : PTm n :=
  (monus (anchor J) one+anchor J)*(two*(q*two)*(num 3+(monus d one*q)*(num 9*anchor J+two)))+
    (monus d one*q)*defectCost (anchor J)

/-- The extra depth that pays the band at the scale of the stage of the level `q`. -/
def slack (q d J L : PTm n) : PTm n := prescribedStage q J L+binaryLength (bandCost q d J)

/-- The depth `T` of the cutoff `X = q·4^T`. -/
def depth (q d J L : PTm n) : PTm n := shell q J L+(shell (q*d) J L+slack q d J L)

/-- The cutoff `X` of the step. -/
def stepCutoff (q d J L : PTm n) : PTm n := cutoff q two (depth q d J L)

/-- The length of the band `[X, dX]`, in units of `q`. -/
def bandLength (q d J L : PTm n) : PTm n := monus d one*unit (two*depth q d J L)

/-- The numerator of the sampling error of the prime step at the cutoff `X`. -/
def sampleCost (q d J L : PTm n) : PTm n :=
  (monus (anchor J) one+anchor J)*(stepCutoff q d J L*num 316)+(one*stepCutoff q d J L)*num 316

/-- The floor of the phase clock of one step. -/
def phaseFloorStep (q d J L a b u v den : PTm n) : PTm n :=
  phaseFloor q J L (shell (q*d) J L+slack q d J L) a b u v den+
    (phaseFloor (q*d) J L (shell q J L+slack q d J L) a b u v den+
      (phaseClock (stepCutoff q d J L) (q*bandLength q d J L) a b u v den (anchor J) two
          (depth q d J L)+
        (prescribedStage q J L+binaryLength (sampleCost q d J L))))

/-- The floor of the weight clock of one step. -/
def weightFloorStep (q d J L p a b u v den : PTm n) : PTm n :=
  weightFloor q J L p b+(weightFloor (q*d) J L p b+
    (rawClock p b+weightClockFor (stepCutoff q d J L) p d a b u v den zero))

/-! ### The step -/

/-- **The Euler relation between the stored tables of the levels `q·d` and `q`**, at a point with
`Re s ≥ 1/2`. See the module documentation. -/
theorem value_prime_step (q d J L K p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] prime d) (hnew : Γ ⊢[PRAAx] neg (dvd d q))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (hp : Γ ⊢[PRAAx] le (phaseFloorStep q d J L a b u v den) p)
    (hK : Γ ⊢[PRAAx] le (weightFloorStep q d J L p a b u v den) K) :
    let z := centeredQuery J a b u v den
    let k := prescribedStage q J L
    let k' := prescribedStage (q*d) J L
    let U := unitDirichletRow q K p d a b u v den
    Γ ⊢[PRAAx] distanceBounded (principalValue (q*d) J k' z)
      (qsub (principalValue q J k z) (qmul U (principalValue q J k z)))
      (cost (q*d) J*unit k+(one+((one+cost q J)+num 3*cost q J))*unit k') (unit k'*unit k) := by
  intro z k k' U
  let A := anchor J
  let C := monus A one+A
  let e := monus d one
  let sh := shell q J L
  let sh' := shell (q*d) J L
  let s := slack q d J L
  let T := depth q d J L
  let X := stepCutoff q d J L
  let Lb := bandLength q d J L
  let R' := rawCorrected (d*X) (q*d) K p a b u v den A z
  let R₁ := rawCorrected (d*X) q K p a b u v den A z
  let R₀ := rawCorrected X q K p a b u v den A z
  let P := principalValue q J k z
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hd.andE₁
  have hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hq hd1
  have hA := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  have hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one :=
    bounded_sum_one (radius_bounded _ one (le_refl _))
      (PrincipalTaylorCommonCutoff.report_integral_radius_at 3 J z hz)
  -- the cutoff
  have floorX : Γ ⊢[PRAAx] le (num 10*A) X :=
    le_trans (shell_cutoff_floor q J L hq) (cutoff_monotone q two (le_add_right _ _))
  have hAX : Γ ⊢[PRAAx] le A X := le_trans (by ipra_le!) floorX
  have hUT : Γ ⊢[PRAAx] le (unit (two*T)) X :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*T)) hq)
  -- the clocks
  have hk := unit_positive (Γ := Γ) k
  have hk' := unit_positive (Γ := Γ) k'
  have hpp := unit_positive (Γ := Γ) p
  -- the level `q` at the cutoff `X`
  have d2 : Γ ⊢[PRAAx] distanceBounded R₀ P (cost q J) (unit k) :=
    against_prescribed_half q J L (sh'+s) K p a b u v den hq hL hb hden ha hPhase hCoord hz
      (le_trans (le_add_right _ _) hp) (le_trans (le_add_right _ _) hK)
  -- the level `q·d` at the cutoff `d·X`
  have eLen : Γ ⊢[PRAAx] PrincipalPrescribedCofinalComparison.length (q*d) J L (sh+s) ≐ d*X :=
    (congrMul (.eqRefl (q*d)) (congrAp2 powF (by ipra_ring) (.eqRefl two))).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] (q*d)*unit (two*(sh+(sh'+s))) ≐ d*(q*unit (two*(sh+(sh'+s)))))
  have read' : Γ ⊢[PRAAx]
      rawCorrected (PrincipalPrescribedCofinalComparison.length (q*d) J L (sh+s)) (q*d) K p a b u v
        den A z ≐ R' := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : PTm 11) with [eLen,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _] using [subst_rawCorrected]
  have d1 : Γ ⊢[PRAAx] distanceBounded (principalValue (q*d) J k' z) R' (cost (q*d) J) (unit k') :=
    distance_symmetric _ _ _ _ hk' (distance_congr read' (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (against_prescribed_half (q*d) J L (sh+s) K p a b u v den hqd hL hb hden ha hPhase
        hCoord hz (le_trans (le_trans (le_add_right _ _) (le_add_left _ _)) hp)
        (le_trans (le_trans (le_add_right _ _) (le_add_left _ _)) hK)))
  -- the band from `X` to `d·X` at the level `q`
  have eBand : Γ ⊢[PRAAx] X+q*Lb ≐ d*X :=
    (by ipra_ring : Γ ⊢[PRAAx] q*unit (two*T)+q*(e*unit (two*T)) ≐
        (one+e)*(q*unit (two*T))).eqTrans
      (congrMul (eq_add_of_le hd1).eqSymm (.eqRefl _))
  have readB : Γ ⊢[PRAAx] rawCorrected (X+q*Lb) q K p a b u v den A z ≐ R₁ := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : PTm 11) with [eBand,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _] using [subst_rawCorrected]
  have d3' : Γ ⊢[PRAAx] distanceBounded R₁ R₀ one (unit k) :=
    distance_radius_mono _ _ _ _ one (unit k) (unit_positive T) hk
      (pay_at _ k T (le_trans (le_add_left _ _) (le_add_left _ _)))
      (distance_congr readB (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (band_at_later q X Lb K p a b u v den A two T (e*q) A z C A hq hb ha hden hPhase hAX
          hUT (le_of_eq_add (d := zero) (by dsimp only [Lb, bandLength, e, T]; ipra_ring))
          hC floorX hCoord hA (.eqRefl _)
          (le_trans (le_trans (le_add_right _ _) (le_trans (le_add_left _ _) (le_add_left _ _))) hp)
          (le_trans (le_trans (le_add_right _ _) (le_trans (le_add_left _ _) (le_add_left _ _))) hK)))
  -- the prime step at the cutoff `X`
  have d4 : Γ ⊢[PRAAx] distanceBounded R' (qsub R₁ (qmul U R₀)) one (unit k) :=
    distance_radius_mono _ _ _ _ one (unit k) hpp hk
      (pay_at _ k p
        (le_trans (le_trans (le_add_left _ _) (le_trans (le_add_left _ _) (le_add_left _ _))) hp))
      (corrected_prime_step q d X K p a b u v den A z C hq hd hnew (le_trans (unit_positive _) hUT)
        hb hden hC
        (le_trans (le_trans (le_add_left _ _) (le_trans (le_add_left _ _) (le_add_left _ _))) hK))
  -- assembly
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hk' hk d1
    (distance_triangle_same R' _ _ one _ (unit k) hk d4
      (distance_difference_same R₁ (qmul U R₀) P (qmul U P) _ _ (unit k) hk
        (distance_triangle_same R₁ R₀ P one (cost q J) (unit k) hk d3' d2)
        (distance_mul_left_one hk (row_bound q K p d a b u v den hd1 hden) d2)))

#print axioms shell_cutoff_floor
#print axioms value_prime_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelChangeValue
