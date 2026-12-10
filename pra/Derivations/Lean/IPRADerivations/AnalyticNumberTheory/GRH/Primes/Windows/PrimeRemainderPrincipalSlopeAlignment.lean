import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRawSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealValueAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedDerivativeClock
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerOrdinateRecoding

/-! The original principal derivative is computed by the pole-corrected
slope of the actual strict-right Dirichlet prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalSlopeAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open CorrectedCharacterScheduledTail (body_at subst_tableData)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical canonical_pair positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalPrefixStep (logHead principal_prefix_step)
open PrimeRemainderPrincipalRawSlope (corrected_slope_step log_head_bound)
open PrimeRemainderPrincipalRealDerivative (derivative meshError)
open PrimeRemainderPrincipalRealLogDerivative (value)
open PrimeRemainderPrincipalRealValueAlignment (report_against_raw_product witnessLength)
open PrimeRemainderRetainedDerivativeClock
  (clocks_pays_prefix cutoff cutoffBits cutoff_bits_le_step halfHeight height logPrecision mesh_pays_prefix
   precisionFloor rate rowCost shell stepDen stepExponent tailOffset valuePrecision)
open PrimeRemainderRetainedRealChart (forward_chart_guard forward_increment)
open PrimeRemainderRealWeightStep (coordinate_shift)
open PrincipalPrescribedCofinalComparison (length)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightUniformDerivative (innerNumerator scheduled_adjacent_derivative_error)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorCommonHead (unitTable subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorStageAgreement (queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RawCharacterDyadicRate (gap)
open RetainedEulerOrdinateRecoding (weighted_phase_scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def reserve (r q J : PTm n) : PTm n := r+binaryLength (meshError q J)

def stageFloor (r q J b g : PTm n) : PTm n :=
  let w := reserve r q J
  let D := stepDen w q J b
  let s := valuePrecision w q J b
  queryStage q J s (b+g) zero zero+queryStage q J s (b*D+(g*D+b)) zero zero

def phaseFloor (r q J b g : PTm n) : PTm n :=
  let w := reserve r q J
  let D := stepDen w q J b
  let X := cutoff w q J b
  let s := valuePrecision w q J b
  let a := b+g
  let A := b*D+(g*D+b)
  let T := b*D
  PrincipalPrescribedCofinalComparison.phaseFloor q J (witnessLength s q J a) (binaryLength X) a b zero zero b+
    PrincipalPrescribedCofinalComparison.phaseFloor q J (witnessLength s q J A) (binaryLength X) A T zero zero T+
    precisionFloor w q J b+num 7

def weightFloor (r q J b g p : PTm n) : PTm n :=
  let w := reserve r q J
  let D := stepDen w q J b
  let s := valuePrecision w q J b
  let T := b*D
  let a := b+g
  let A := T+(g*D+b)
  PrincipalPrescribedCofinalComparison.weightFloor q J (witnessLength s q J a) p b+
    PrincipalPrescribedCofinalComparison.weightFloor q J (witnessLength s q J A) p T+
    PrimeRemainderRealWeightStep.weightFloor p b D

def bareCutoff (r q J b : PTm n) : PTm n := cutoff (reserve r q J) q J b

private theorem real_raw_scaled (X q K p a b den D : PTm n)
    (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rawHead X q K p a b zero zero den ≐ rawHead X q K p a b zero zero (den*D) := by
  unfold rawHead
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift z; let i : PTm (n+1) := var 0; let Δ := lt i (sh X) :: Γ.map Fm.shift
  have normalize : Δ ⊢[PRAAx] ComplexQuarticVariation.weightedPhase (sh K) (sh p) (sh a) (sh b)
      (zero*sh D) (zero*sh D) (sh den*sh D) (succ i) ≐
      ComplexQuarticVariation.weightedPhase (sh K) (sh p) (sh a) (sh b)
        zero zero (sh den*sh D) (succ i) := by
    ipra_congr (ComplexQuarticVariation.weightedPhase (var 0) (var 1) (var 2) (var 3)
      (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, zero_mul _, zero_mul _, .eqRefl _, .eqRefl _]
  simpa only [sh,Δ,i,Syn.shift,subst_tableData,subst_unitTable,PTm.subst_mul,PTm.subst_zero] using
    (body_at (Γ := Δ) (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b) zero zero (sh den) i).eqTrans
      ((qmul_congr (.eqRefl _) ((weighted_phase_scaled (Γ := Δ) (sh K) (sh p) (sh a) (sh b) zero zero (sh den) (sh D)
        (succ i) (Order.shift_one_le hden).wk (Order.shift_one_le hD).wk).eqTrans normalize)).eqTrans
        (body_at (Γ := Δ) (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b) zero zero (sh den*sh D) i).eqSymm)

private theorem refine_argument (b g D : PTm n) :
    Γ ⊢[PRAAx] b*D+(g*D+b) ≐ (b+g)*D+b := by ipra_ring

private theorem principal_forward (q J k a b D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient (value q J k a b) (value q J k (a*D+b) (b*D)) D)
      (derivative q J k b a) (meshError q J) D := by
  let z := centeredVertex J b zero a zero; let T := b*D
  let A := a*D+b; let v := centeredVertex J T zero A zero
  have hT := positive_product (Γ := Γ) _ _ hb hD
  have inside (S i : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le S i)
      (h4 : Γ ⊢[PRAAx] le i (num 4*S)) :
      Γ ⊢[PRAAx] bounded (centeredVertex J S zero i zero) (innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J S zero i zero hS (by ipra_le sl hi + 𝔞 i) h4 (zero_le _) (zero_le _)
  have can (S i : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
      Γ ⊢[PRAAx] canonical (centeredVertex J S zero i zero) :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  exact scheduled_adjacent_derivative_error q J k z v D hq hD
    (inside b a hb ha (by ipra_le sl h3 + 𝔞 b))
    (inside T A hT (by dsimp only [T, A]; ipra_le 𝔞 D * sl ha + 𝔞 b) (forward_chart_guard a b D h3 hD))
    (can b a hb) (can T A hT) (forward_increment J a b D hb hD)

private theorem long_witness (q J L X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le X (length q J L (binaryLength X)) := by
  let t := PrincipalPrescribedCofinalComparison.shell q J L+binaryLength X
  have h : Γ ⊢[PRAAx] le (binaryLength X) (two*t) := by
    dsimp only [t]; ipra_le 2*𝔞 (PrincipalPrescribedCofinalComparison.shell q J L) + 𝔞 (binaryLength X)
  exact le_trans (binary_length_correct X).andE₁ (by
    change Γ ⊢[PRAAx] le (unit (binaryLength X)) (q*unit (two*t))
    ipra_le 𝔞 (unit (two*t)) * sl hq + sl (unit_monotone h))

private theorem report_tail_paid (w q J b : PTm n) :
    Γ ⊢[PRAAx] le (PrimeRemainderPrincipalPrescribedReal.tailCost (rate b)*unit (valuePrecision w q J b))
      (unit (shell w q J b)) := by
  let R := rate b; let s := valuePrecision w q J b
  have pay : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalPrescribedReal.tailCost R) (num 16*unit R) := by
    unfold PrimeRemainderPrincipalPrescribedReal.tailCost; ipra_le 4 * sl (unit_positive R) + 2
  have later : Γ ⊢[PRAAx] le (s+R+num 4) (shell w q J b) := by
    dsimp only [s, R, shell, tailOffset, valuePrecision, RawCharacterFractionalLogName.tailIndex, logPrecision]
    ipra_le 𝔞 w + 4 * 𝔞 (RawCharacterFractionalLogTail.strideBudget one b) + 3
  have powers : Γ ⊢[PRAAx] (num 16*unit R)*unit s ≐ unit (s+R+num 4) :=
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (unit s*unit R)*num 16).eqTrans
      ((congrMul (pw_add two s R).eqSymm (pw_numeral 2 4).eqSymm).eqTrans (pw_add two (s+R) (num 4)).eqSymm)
  exact le_trans (mul_le_mul_right (unit s) pay) (le_congr powers.eqSymm (.eqRefl _) (unit_monotone later))

private theorem principal_mesh_paid (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (meshError q J*unit (logPrecision (reserve r q J))) (stepDen (reserve r q J) q J b) := by
  let w := reserve r q J; let h := height w q J b
  have ready : Γ ⊢[PRAAx] le (logPrecision w) h := by
    dsimp only [h, height, halfHeight, logPrecision]
    ipra_le 𝔞 w + 8 + 2 * 𝔞 (binaryLength (rate b*(num 8+tailOffset w b))) +
      2 * 𝔞 (binaryLength (PrimeRemainderRetainedRealChart.stepCost q J))
  have cap : Γ ⊢[PRAAx] le (meshError q J) (unit h) := le_trans (binary_length_correct (meshError q J)).andE₁
    (unit_monotone (by dsimp only [w, reserve, logPrecision] at ready ⊢; ipra_le sl ready + 𝔞 r + 4))
  exact le_trans (le_congr (.eqRefl _) (pw_add two h h).eqSymm (Common.mul_le_mul cap (unit_monotone ready)))
    (unit_monotone (by unfold stepExponent; dsimp only [h]; ipra_le 2 * 𝔞 h))

/-- Read the true late principal Taylor derivative against the exact
finite pole-corrected logarithmic slope at a variable strict-right point. -/
theorem report_against_raw_slope (r q J u p K b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (h3 : Γ ⊢[PRAAx] le (b+g) (num 3*b))
    (hu : Γ ⊢[PRAAx] le (stageFloor r q J b g) u)
    (hp : Γ ⊢[PRAAx] le (phaseFloor r q J b g) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor r q J b g p) K) :
    let X := bareCutoff r q J b
    let W := rawHead X q K p (b+g) b zero zero b
    let M := logHead X q K p (b+g) b zero zero b
    Γ ⊢[PRAAx]
      distanceBounded (value q J (reportStage q J u) (b+g) b) (qmul (radiusPoint g b) W) one (unit r) ⋏
      distanceBounded (derivative q J (reportStage q J u) b (b+g)) (qsub W (qmul (radiusPoint g b) M)) one (unit r) := by
  intro X W M
  let w := reserve r q J; let s := valuePrecision w q J b; let l := logPrecision w
  let U := unit l; let D := stepDen w q J b; let R := rate b; let B := cutoffBits w q J b
  let t := shell w q J b; let a := b+g; let T := b*D; let v := g*D+b; let A := T+v
  let W' := rawHead X q K p (a*D+b) T zero zero b; let x := radiusPoint g b; let h := radiusPoint one D
  let k := reportStage q J u; let steps := binaryLength X
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _; have hU : Γ ⊢[PRAAx] le one U := unit_positive l
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ Common.one_le_two hb
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ hb hD; have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have a4 : Γ ⊢[PRAAx] le a (num 4*b) := by dsimp only [a]; ipra_le sl h3 + 𝔞 b
  have eq := refine_argument (Γ := Γ) b g D
  have A4 := le_congr eq.eqSymm (.eqRefl _) (forward_chart_guard a b D h3 hD)
  have rawGap : Γ ⊢[PRAAx] gap R a b := .andI ha (by dsimp only [a, R, rate]; ipra_le 2 * 𝔞 b * sl hg + 𝔞 b)
  have futureGap : Γ ⊢[PRAAx] gap R A T :=
    .andI (le_add_right _ _) (by dsimp only [T, A, v]; dsimp only [a] at rawGap; ipra_le 𝔞 D * sl rawGap.andE₂ + 𝔞 R * 𝔞 b)
  have hP : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ _) hp
  have p0 := le_trans (le_add_right (PrincipalPrescribedCofinalComparison.phaseFloor q J (witnessLength s q J a)
      steps a b zero zero b) (PrincipalPrescribedCofinalComparison.phaseFloor q J (witnessLength s q J A)
      steps A T zero zero T)) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hp))
  have p1 : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.phaseFloor q J (witnessLength s q J A) steps A T zero zero T) p :=
    le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hp))
  have K0 : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.weightFloor q J (witnessLength s q J a) p b) K :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hK)
  have K1 : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.weightFloor q J (witnessLength s q J A) p T) K :=
    le_trans (le_add_left _ _) (le_trans (le_add_right _ _) hK)
  have chart0 := report_against_raw_product s q J u steps K p b g R t hq hb a4 hP hR rawGap
    (le_trans (le_add_right _ _) hu) (report_tail_paid w q J b) (long_witness q J _ X hq) p0 K0
  have chart1 := report_against_raw_product s q J u steps K p T v R t hq hT A4 hP hR futureGap
    (le_trans (le_add_left _ _) hu) (report_tail_paid w q J b) (long_witness q J _ X hq) p1 K1
  have tv : Γ ⊢[PRAAx] value q J k A T ≐ value q J k (a*D+b) T := by
    apply GaussianRationalTranslation.evaluate_congr (.eqRefl _)
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,.eqRefl T,.eqRefl zero,eq,.eqRefl zero] using [ChangedLevelGridMesh.subst_centeredVertex]
  have headEq : Γ ⊢[PRAAx] rawHead X q K p A T zero zero T ≐ W' :=
    (by ipra_congr (rawHead (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
          with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,eq,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
          using [PrincipalTaylorCommonRowError.subst_rawHead] :
        Γ ⊢[PRAAx] rawHead X q K p A T zero zero T ≐ rawHead X q K p (a*D+b) T zero zero T).eqTrans
      (real_raw_scaled X q K p (a*D+b) T b D hb hD).eqSymm
  have divided := distance_mul_left_one (unit_positive s) (radius_bounded D one (le_refl _))
    (difference_distance _ _ _ _ (num 4) (num 4) (unit s) (unit_positive s)
      (distance_congr tv (qmul_congr (coordinate_shift (Γ := Γ) g b D hb hD).eqSymm headEq) (.eqRefl _) (.eqRefl _) chart1) chart0)
  have sEq : Γ ⊢[PRAAx] unit s ≐ D*(U*num 4) :=
    (pw_add two (stepExponent w q J b) (w+num 6)).eqTrans (congrMul (.eqRefl _)
      ((congrAp2 powF (by unfold l logPrecision; ipra_ring : Γ ⊢[PRAAx] w+num 6 ≐ l+two) (.eqRefl _)).eqTrans
        ((pw_add two l two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2)))))
  have eS := natEq sEq
  have valueErr := distance_radius_mono _ _ _ _ two U (unit_positive s) hU (by ipra_le 0 with 2 * eS) divided
  have bare := principal_prefix_step q K p a b zero zero b D B X hq hP hb ha hb hD (le_refl _)
    (cutoff_bits_le_step w q J b) (le_trans (le_add_left _ _) hK)
  have clk : Γ ⊢[PRAAx] le (D*rowCost X B*U) (unit p) :=
    clocks_pays_prefix w q J b p (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) hp))
  have mesh : Γ ⊢[PRAAx] le (two*(B*B)*(one+B)*U) D := mesh_pays_prefix w q J b
  have bareErr := distance_radius_mono _ _ _ _ two U (positive_product _ _ hD (unit_positive p)) hU
    (by dsimp only [rowCost] at clk; ipra_le 𝔞 D * sl clk + 𝔞 (unit p) * sl mesh) bare
  have hS : Γ ⊢[PRAAx] le one t := by
    dsimp only [t, shell, tailOffset]
    ipra_le 𝔞 (stepExponent w q J b) + 𝔞 w + 𝔞 (rate b) + 𝔞 (RawCharacterFractionalLogName.tailIndex (logPrecision w) one b) + 7
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hS hR
  have logPay : Γ ⊢[PRAAx] le (two*B*(one+B)*U) D :=
    le_trans (by ipra_le 2 * 𝔞 B * (1 + 𝔞 B) * 𝔞 U * sl hB) (mesh_pays_prefix w q J b)
  have xCap : Γ ⊢[PRAAx] bounded x (num 3) one :=
    bounded_radius_mono _ _ _ _ _ hb (le_refl _) (by ipra_le sl h3 + 𝔞 b) (radius_bounded g b hb)
  have raw := corrected_slope_step D x W W' M (two*B*(one+B)) U hD hU (sum_canonical _ _ _)
    xCap (log_head_bound X q K p a b zero zero b B hq hP hb ha hb (le_refl _)) logPay bareErr
  have first := distance_symmetric _ _ _ _ hU
    (distance_radius_mono _ _ _ _ one U hD hU (by ipra_le sl (principal_mesh_paid r q J b))
      (principal_forward q J k a b D hq hb ha h3 hD))
  have total := distance_triangle_same _ _ _ _ _ _ hU first (distance_triangle_same _ _ _ _ _ _ hU valueErr raw)
  have hw : Γ ⊢[PRAAx] le (unit r) (unit w) := unit_monotone (le_add_right _ _)
  have eU := natEq (show Γ ⊢[PRAAx] U ≐ num 16*unit w from
    ((pw_add two w (num 4)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 4))).eqTrans (mul_comm _ _))
  exact .andI (distance_radius_mono _ _ _ _ one (unit r) (unit_positive s) (unit_positive r)
      (by ipra_le 64 * 𝔞 (unit w) * sl hD + 4 * sl hw + 60 * 𝔞 (unit w) with eS + 4 * 𝔞 D * eU) chart0)
    (distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r)
      (by ipra_le 12 * sl hw + 4 * 𝔞 (unit w) with eU) total)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalSlopeAlignment
