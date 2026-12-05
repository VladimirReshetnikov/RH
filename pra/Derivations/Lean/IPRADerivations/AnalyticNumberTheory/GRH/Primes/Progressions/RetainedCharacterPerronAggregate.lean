import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPrincipalMixedPerronAverage
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportAverageAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalJointReportBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterHarmonicCutoffReadback
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic

/-! The complete original nonprincipal Perron averages, together with
the one principal row, approximate the literal harmonic progression. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronAggregate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianScalarExponentialProductTail (sum_bound termsBounded)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open CountedGridResolutionTerm (majorantT)
open NonprincipalReportGridAcceptance (nonprincipalAt)
open OneSidedReportScaleTerms (reportHT reportJT reportLT subst_reportHT subst_reportJT subst_reportLT)
open PrincipalTaylorPrescribedBudget (majorantBits)
open QuarticTaylorBudgets (subst_strictBinaryLength)
open RetainedNonprincipalReportAverageAlignment (certified_report_average_bound)
open RetainedPrincipalJointReportBound (certified_principal_report_average_bound)
open RetainedRightContourValueTransfer (valueClock subst_weightNumerator)
open RetainedRightScheduledEulerQuotient (observationPrecision subst_observationPrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalHorner (qadd qzero canonical subst_qadd positive_product ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (columnSumBody columnFirst)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianReconstructionRoots (distance_triangle distance_zero_iff)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qzero_add)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GeneratedExponentTables (block count subst_count)
open PrimePowerCutoffTable (retainedCount cutoffTable shift_retainedCount shift_cutoffTable)
open ComparatorHarmonicProgressions (harmonicWeight)
open RetainedCharacterHarmonicSum (weightedData subst_weightedData)
open RetainedCharacterHarmonicFubini (matrixBody characterFirst character_first_against_progression)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterHarmonicCutoffReadback
  (sampled_average_against_character_row sampled_average_against_character_row_retained
    principalHarmonicData subst_principalHarmonicData principalHarmonicBody principalHarmonicCoefficient
    principal_harmonic_body_at principal_harmonic_cutoff_readback)
open RetainedPrincipalMixedPerronAverage
  (sampled_average_against_cutoff_sum sampled_average_against_retained_cutoff_sum)
open RetainedComparatorHarmonicCutoff (rowErrorNumerator rowErrorDenominator subst_rowErrorNumerator
  subst_rowErrorDenominator row_error_denominator_positive principal_coefficient_against_harmonic)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedPrimePowerEulerName (clock subst_clock charClock subst_charClock)
open RetainedPrimePowerCoefficients (coefficientData subst_coefficientData coefficientBody indicator)
open RetainedPrimeAverageUnsmoothing (smoothed cutoff windowData subst_windowData)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_sampledAverage {k : ℕ} (σ : Fin n → PTm k) (s y h q o : PTm n) :
    Syn.subst σ (sampledAverage s y h q o) = sampledAverage (Syn.subst σ s) (Syn.subst σ y) (Syn.subst σ h)
      (Syn.subst σ q) (Syn.subst σ o) := by
  change Syn.subst σ (smoothed coefficientBody y h (coefficientData q o (charClock s) (clock s))) =
    smoothed coefficientBody (Syn.subst σ y) (Syn.subst σ h)
      (coefficientData (Syn.subst σ q) (Syn.subst σ o) (charClock (Syn.subst σ s)) (clock (Syn.subst σ s)))
  simp only [smoothed,cutoff,subst_qadd,subst_sum,subst_windowData,subst_coefficientData,subst_charClock,subst_clock,PTm.subst_succ]

private def averageData (s y h q : PTm n) : PTm n := pairT (pairT s y) (pairT h q)

ipra_subst averageData [subst_pairT]

private def averageBody : PTm 2 :=
  let x := var 1
  let l := fstT x
  let r := sndT x
  sampledAverage (fstT l) (sndT l) (fstT r) (sndT r) (var 0)

private theorem average_body_at (s y h q o : PTm n) :
    Γ ⊢[PRAAx] inst2 averageBody o (averageData s y h q) ≐ sampledAverage s y h q o := by
  let x := averageData s y h q
  have l : Γ ⊢[PRAAx] fstT x ≐ pairT s y := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT x ≐ pairT h q := snd_pair _ _
  simp only [averageBody,inst2,subst_sampledAverage,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (sampledAverage (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst l).eqTrans (fst_pair _ _),(congrSnd l).eqTrans (snd_pair _ _),
      (congrFst r).eqTrans (fst_pair _ _),(congrSnd r).eqTrans (snd_pair _ _),.eqRefl o]
    using [subst_sampledAverage]

/-- Literal sum of the original sampled nonprincipal averages. -/
def nonprincipalAverageSum (s y h q : PTm n) : PTm n :=
  sum averageBody (count q) (averageData s y h q)

/-- The principal row already included once in the exact comparator matrix. -/
def principalRow (s y q X D : PTm n) : PTm n :=
  inst2 (columnSumBody matrixBody) (count q) (pairT (retainedCount y)
    (weightedData q (charClock s) (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D) (cutoffTable y)))

def rowBudget (s y h X D : PTm n) : PTm n :=
  (h*(num 65*binaryLength (y+h)))*rowErrorDenominator (clock s) X D+
    (succ y*rowErrorNumerator (clock s) X D)*num 64

ipra_subst rowBudget [subst_binaryLength,subst_rowErrorDenominator,subst_rowErrorNumerator,subst_clock]

/-- The same unsmoothing allowance, with logarithm retiming charged
only at the retained prime powers of the cutoff. -/
def retainedRowBudget (s y h X D : PTm n) : PTm n :=
  (h*(num 65*binaryLength (y+h)))*rowErrorDenominator (clock s) X D+
    (retainedCount y*rowErrorNumerator (clock s) X D)*num 64

private theorem retained_row_budget_shift (s y h X D : PTm n) :
    Syn.shift (retainedRowBudget s y h X D) =
      retainedRowBudget (Syn.shift s) (Syn.shift y) (Syn.shift h) (Syn.shift X) (Syn.shift D) := by
  unfold retainedRowBudget
  rw [show Syn.shift
      ((h*(num 65*binaryLength (y+h)))*rowErrorDenominator (clock s) X D+
        (retainedCount y*rowErrorNumerator (clock s) X D)*num 64) =
      (Syn.shift h*(num 65*binaryLength (Syn.shift y+Syn.shift h)))*
        rowErrorDenominator (clock (Syn.shift s)) (Syn.shift X) (Syn.shift D)+
        (Syn.shift (retainedCount y)*rowErrorNumerator (clock (Syn.shift s)) (Syn.shift X) (Syn.shift D))*num 64 by
    simp only [Syn.shift,PTm.subst_add,PTm.subst_mul,PTm.subst_num,subst_binaryLength,
      subst_rowErrorDenominator,subst_rowErrorNumerator,subst_clock],
    shift_retainedCount]

private theorem harmonic_mesh_shift (X D : PTm n) :
    Syn.shift (harmonicDyadicMesh X D) = harmonicDyadicMesh (Syn.shift X) (Syn.shift D) := by
  simp only [harmonicDyadicMesh,Syn.shift,pw,blog,subst_ap1,subst_ap2,PTm.subst_num,PTm.subst_add,PTm.subst_mul,PTm.subst_succ]

private theorem harmonic_horizon_shift (X D : PTm n) :
    Syn.shift (harmonicDyadicHorizon X D) = harmonicDyadicHorizon (Syn.shift X) (Syn.shift D) := by
  simp only [harmonicDyadicHorizon,harmonicDyadicMesh,Syn.shift,pw,blog,subst_ap1,subst_ap2,PTm.subst_num,
    PTm.subst_add,PTm.subst_mul,PTm.subst_succ]

private theorem average_sum_against_character_first_using (s y h q X D A : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D)
    (rows :
      let s' := Syn.shift s
      let y' := Syn.shift y
      let h' := Syn.shift h
      let q' := Syn.shift q
      let X' := Syn.shift X
      let D' := Syn.shift D
      let a : PTm (n+1) := var 0
      let Δ := lt a (count q') :: Γ.map Fm.shift
      Δ ⊢[PRAAx] distanceBounded (sampledAverage s' y' h' q' a)
        (inst2 (columnSumBody matrixBody) a (pairT (retainedCount y') (weightedData q' (charClock s')
          (harmonicDyadicMesh X' D') (harmonicDyadicHorizon X' D') (cutoffTable y'))))
        (Syn.shift A) (num 64*rowErrorDenominator (clock s') X' D')) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (characterFirst q (charClock s) y M L) (count q*A) (num 64*rowErrorDenominator (clock s) X D) := by
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let V := principalRow s y q X D
  let x := averageData s y h q
  let z := pairT (retainedCount y) (weightedData q (charClock s) M L (cutoffTable y))
  let B := columnSumBody matrixBody
  let E := num 64*rowErrorDenominator (clock s) X D
  have pos : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 63))
    (row_error_denominator_positive (clock s) X D hX hD)
  have hsum : Γ ⊢[PRAAx] distanceBounded (nonprincipalAverageSum s y h q) (sum B (count q) z) (count q*A) E := by
    refine sum_distance averageBody B (count q) x z A E pos (.allI (.impI ?_))
    let sh (v : PTm n) := Syn.shift v
    let s' := sh s
    let y' := sh y
    let h' := sh h
    let q' := sh q
    let X' := sh X
    let D' := sh D
    let a : PTm (n+1) := var 0
    let Δ := lt a (count q') :: Γ.map Fm.shift
    have e := rows
    have r := distance_congr (average_body_at (Γ := Δ) s' y' h' q' a).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) e
    have z' : Syn.shift z = pairT (retainedCount y')
        (weightedData q' (charClock s') (harmonicDyadicMesh X' D') (harmonicDyadicHorizon X' D') (cutoffTable y')) := by
      rw [show Syn.shift z = pairT (Syn.shift (retainedCount y))
        (Syn.shift (weightedData q (charClock s) M L (cutoffTable y))) by simp only [z,shift_pairT]]
      rw [shift_retainedCount,show Syn.shift (weightedData q (charClock s) M L (cutoffTable y)) =
        weightedData q' (charClock s') (Syn.shift M) (Syn.shift L) (Syn.shift (cutoffTable y)) by
          simp only [q',s',sh,Syn.shift,subst_weightedData,subst_charClock],shift_cutoffTable]
      rw [show Syn.shift M = harmonicDyadicMesh X' D' from harmonic_mesh_shift X D,
        show Syn.shift L = harmonicDyadicHorizon X' D' from harmonic_horizon_shift X D]
    rw [z']
    simpa only [Δ,a,x,B,E,s',y',h',q',X',D',sh,Syn.shift,subst_averageData,subst_count,
      PTm.subst_mul,PTm.subst_num,subst_rowErrorDenominator,subst_clock] using r
  have shifted := bound_congr (sum_difference_cancel_right (nonprincipalAverageSum s y h q) (sum B (count q) z) V).eqSymm
    (.eqRefl _) (.eqRefl _) hsum
  exact distance_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_succ B (count q) z).eqSymm (.eqRefl _) (.eqRefl _) shifted

/-- Sum the original right-edge error over the actual retained ordinals
and add the same original principal entry to both sides. -/
theorem average_sum_against_character_first (s y h q X D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one h)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) (hy : Γ ⊢[PRAAx] le y X) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (characterFirst q (charClock s) y M L) (count q*rowBudget s y h X D) (num 64*rowErrorDenominator (clock s) X D) := by
  refine average_sum_against_character_first_using s y h q X D _ hX hD ?_
  intro s' y' h' q' X' D' a Δ
  have ha : Δ ⊢[PRAAx] lt a (count q') := Prf.hyp0
  have e := sampled_average_against_character_row s' y' h' q' a X' D' (Order.shift_one_le hq).wk ha
    (Order.shift_one_le hh).wk (Order.shift_one_le hX).wk (Order.shift_one_le hD).wk (Order.shift_le hy).wk
  rw [show Syn.shift (rowBudget s y h X D) = rowBudget s' y' h' X' D' by
    simp only [s',y',h',X',D',Syn.shift,subst_rowBudget]]
  exact e

/-- Sum the retained-row logarithm budgets over the actual nonprincipal
ordinals, keeping the exact principal entry on both sides. -/
theorem average_sum_against_character_first_retained (s y h q X D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one h)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) (hy : Γ ⊢[PRAAx] le y X) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (characterFirst q (charClock s) y M L) (count q*retainedRowBudget s y h X D) (num 64*rowErrorDenominator (clock s) X D) := by
  refine average_sum_against_character_first_using s y h q X D _ hX hD ?_
  intro s' y' h' q' X' D' a Δ
  have ha : Δ ⊢[PRAAx] lt a (count q') := Prf.hyp0
  have e := sampled_average_against_character_row_retained s' y' h' q' a X' D' (Order.shift_one_le hq).wk ha
    (Order.shift_one_le hh).wk (Order.shift_one_le hX).wk (Order.shift_one_le hD).wk (Order.shift_le hy).wk
  rw [retained_row_budget_shift]
  exact e

private theorem average_sum_against_progression_using (s y h q X D r A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le one y) (hyX : Γ ⊢[PRAAx] le y X) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s))
    (hmean : Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (characterFirst q (charClock s) y (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D))
      (count q*A) (num 64*rowErrorDenominator (clock s) X D)) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    let E := num 64*rowErrorDenominator (clock s) X D
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      ((count q*A)*pw two r+(retainedCount y*L)*E) (E*pw two r) := by
  have hX := le_trans hy hyX
  have pos := positive_product _ _ (Common.one_le_succ (num 63)) (row_error_denominator_positive (clock s) X D hX hD)
  exact distance_triangle _ _ _ _ _ _ _ pos (unit_positive r)
    hmean
    (character_first_against_progression q (charClock s) y X D r hq hy hyX hD hc)

/-- The original sampled nonprincipal averages and the literal principal
row recover the comparator progression numerator with explicit finite
clock, mesh and unsmoothing errors. -/
theorem average_sum_against_progression (s y h q X D r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one h)
    (hy : Γ ⊢[PRAAx] le one y) (hyX : Γ ⊢[PRAAx] le y X) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s)) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    let E := num 64*rowErrorDenominator (clock s) X D
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      ((count q*rowBudget s y h X D)*pw two r+(retainedCount y*L)*E) (E*pw two r) :=
  average_sum_against_progression_using s y h q X D r _ hq hy hyX hD hc
    (average_sum_against_character_first s y h q X D hq hh (le_trans hy hyX) hD hyX)

/-- Recover the same comparator progression, charging the logarithm
retiming only on the retained prime-power rows. -/
theorem average_sum_against_progression_retained (s y h q X D r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one h)
    (hy : Γ ⊢[PRAAx] le one y) (hyX : Γ ⊢[PRAAx] le y X) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s)) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    let E := num 64*rowErrorDenominator (clock s) X D
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      ((count q*retainedRowBudget s y h X D)*pw two r+(retainedCount y*L)*E) (E*pw two r) :=
  average_sum_against_progression_using s y h q X D r _ hq hy hyX hD hc
    (average_sum_against_character_first_retained s y h q X D hq hh (le_trans hy hyX) hD hyX)

/-- The original left-grid bit accepts for every retained nonprincipal ordinal. -/
def reportOrdinalsAccepted (n₀ y q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (count (Syn.shift q)) ⟶
    let A := entry (block (Syn.shift q)) (var 0)
    nonprincipalAt (sndT A) (Syn.shift q) (fstT A) (Syn.shift n₀) (Syn.shift y) ≐ one)

/-- The nonprincipal observation is shared by all retained ordinals. -/
def nonprincipalReportObservation (v q y H : PTm n) : PTm n :=
  observationPrecision (succ (valueClock v y (reportHT y) H)) q (reportJT q y)

ipra_subst nonprincipalReportObservation [valueClock,two,subst_strictBinaryLength,subst_weightNumerator,
  subst_reportHT,subst_reportJT,subst_observationPrecision]

private def reportRadius (n₀ y : PTm n) : PTm n :=
  succ (isqrt y)*(reportLT n₀*reportLT n₀)

ipra_subst reportRadius [isqrt,subst_ap1,subst_reportLT]

/-- Sum the actual nonprincipal smoothed averages on their shared clock.
The hypothesis supplies the original grid check at each retained ordinal. -/
theorem certified_nonprincipal_average_sum (v n₀ y q H : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hcert : Γ ⊢[PRAAx] reportOrdinalsAccepted n₀ y q) :
    let s := nonprincipalReportObservation v q y H
    let h := reportHT y
    Γ ⊢[PRAAx] bounded (nonprincipalAverageSum s y h q) (count q*(num 5637*reportRadius n₀ y)) one := by
  intro s h
  let R := num 5637*reportRadius n₀ y
  refine sum_bound averageBody (count q) (averageData s y h q) R one (le_refl one) (.allI (.impI ?_))
  let sh (a : PTm n) := Syn.shift a
  let q' := sh q
  let v' := sh v
  let n₀' := sh n₀
  let y' := sh y
  let H' := sh H
  let o : PTm (n+1) := var 0
  let Δ := lt o (count q') :: Γ.map Fm.shift
  have ho : Δ ⊢[PRAAx] lt o (count q') := Prf.hyp0
  have cert : let A := entry (block q') o
      Δ ⊢[PRAAx] nonprincipalAt (sndT A) q' (fstT A) n₀' y' ≐ one :=
    .impE hcert.allOpen.wk ho
  have hnShift : Δ ⊢[PRAAx] le (num 100) n₀' :=
    by simpa only [Δ,n₀',sh,Syn.shift,PTm.subst_num] using (Order.shift_le hn₀).wk
  have hyShift : Δ ⊢[PRAAx] le (num 100) y' :=
    by simpa only [Δ,y',sh,Syn.shift,PTm.subst_num] using (Order.shift_le hy).wk
  have hyn' : Δ ⊢[PRAAx] le y' (two*n₀') :=
    by simpa only [Δ,y',n₀',sh,Syn.shift,two,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul] using
      (Order.shift_le hyn).wk
  have hv' : Δ ⊢[PRAAx] le v' (majorantBits q' (reportJT q' y')) := by
    simpa only [Δ,q',v',y',sh,Syn.shift,majorantBits,subst_reportJT,subst_binaryLength,
      majorantT,pw,subst_ap2,two,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,PTm.subst_add,PTm.subst_num] using
      (Order.shift_le hv).wk
  have win : Δ ⊢[PRAAx] le (succ (reportJT q' y')) H' := by
    simpa only [Δ,q',y',H',sh,Syn.shift,PTm.subst_succ,subst_reportJT] using (Order.shift_le hWin).wk
  have band : Δ ⊢[PRAAx] le H' (reportJT q' y'+num 8) := by
    simpa only [Δ,q',y',H',sh,Syn.shift,PTm.subst_add,PTm.subst_num,subst_reportJT] using (Order.shift_le hH).wk
  have b : Δ ⊢[PRAAx] bounded (sampledAverage (nonprincipalReportObservation v' q' y' H')
      y' (reportHT y') q' o) (num 5637*reportRadius n₀' y') one :=
    certified_report_average_bound v' n₀' y' q' o H' one one hnShift hyShift hyn'
      (Order.shift_one_le hq).wk (Order.shift_le hqn).wk ho win band hv' cert
  have term := bound_congr (average_body_at (Γ := Δ) (nonprincipalReportObservation v' q' y' H')
    y' (reportHT y') q' o).eqSymm (.eqRefl _) (.eqRefl _) b
  simpa only [Δ,v',q',y',H',n₀',o,s,h,R,sh,Syn.shift,subst_count,subst_averageData,
    subst_nonprincipalReportObservation,subst_reportHT,subst_reportRadius,PTm.subst_mul,PTm.subst_num,
    PTm.subst_succ,PTm.subst_zero,one] using term

/-- The full sum of sampled character averages is close to the literal
principal center on the original common report interval. -/
theorem certified_report_character_average (v n₀ y q H : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hny : Γ ⊢[PRAAx] le n₀ y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hleft : Γ ⊢[PRAAx] leftCertificateBit q n₀ y ≐ one)
    (hord : Γ ⊢[PRAAx] reportOrdinalsAccepted n₀ y q) :
    let h := reportHT y
    let J := reportJT q y
    let L := reportLT n₀
    let s := nonprincipalReportObservation v q y H
    let p := RetainedPrincipalFiniteEulerSchedule.sampleClock q J L
    let nonprincipal := nonprincipalAverageSum s y h q
    let principal := RetainedPrincipalMixedPerronAverage.sampledAverage q p y h
    Γ ⊢[PRAAx] distanceBounded (qadd nonprincipal principal) (RetainedPrincipalPoleCenter.center y h)
      ((num 5637*count q+num 5638)*reportRadius n₀ y) one := by
  intro h J L s p nonprincipal principal
  let C := RetainedPrincipalPoleCenter.center y h
  let R := reportRadius n₀ y
  have hn : Γ ⊢[PRAAx] bounded nonprincipal (count q*(num 5637*R)) one :=
    certified_nonprincipal_average_sum v n₀ y q H hn₀ (le_trans hn₀ hny) hyn hq hqn hv hWin hH hord
  have hp : Γ ⊢[PRAAx] distanceBounded principal C (num 5638*R) one :=
    certified_principal_report_average_bound v n₀ y q H one one hn₀ hny hyn hq hqn hv hWin hH hleft
  have hc : Γ ⊢[PRAAx] canonical C := ofGaussian_canonical _ _ Common.one_le_two
  have joined := GaussianNameArithmetic.sum_distance nonprincipal qzero principal C
    (count q*(num 5637*R)) (num 5638*R) one (le_refl one)
    ((distance_zero_iff _ _ _ (le_refl one)).iffMpr hn) hp
  exact distance_congr (.eqRefl _) (qzero_add _ hc) (by ipra_ring) (.eqRefl _) joined

/-- Add the exact principal smoothing cost to the finite logarithm retiming. -/
def principalRowError (p y h X D : PTm n) : PTm n :=
  (h*binaryLength (y+h))*rowErrorDenominator p X D+succ y*rowErrorNumerator p X D

private theorem shift_principal_harmonic_data (q X D : PTm n) :
    Syn.shift (principalHarmonicData q (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D)) =
      principalHarmonicData (Syn.shift q) (harmonicDyadicMesh (Syn.shift X) (Syn.shift D))
        (harmonicDyadicHorizon (Syn.shift X) (Syn.shift D)) := by
  rw [show Syn.shift (principalHarmonicData q (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D)) =
      principalHarmonicData (Syn.shift q) (Syn.shift (harmonicDyadicMesh X D))
        (Syn.shift (harmonicDyadicHorizon X D)) by
      simp only [Syn.shift,subst_principalHarmonicData],
    harmonic_mesh_shift X D, harmonic_horizon_shift X D]

private theorem principal_harmonic_cutoff_rows (p y q X D : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) (hy : Γ ⊢[PRAAx] le y X) :
    let z := principalHarmonicData q (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D)
    let A := rowErrorNumerator p X D
    let E := rowErrorDenominator p X D
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift y)) ⟶
      distanceBounded (RetainedPrincipalMixedPerronColumns.coefficient (Syn.shift q) (Syn.shift p) (var 0))
        (inst2 principalHarmonicBody (var 0) (Syn.shift z)) (Syn.shift A) (Syn.shift E)) := by
  intro z A E
  dsimp only [z]
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (succ (sh y)) :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] le j (sh X) :=
    le_trans (Order.le_of_lt_succ Prf.hyp0) (Order.shift_le hy).wk
  have retime := principal_coefficient_against_harmonic (sh q) (sh p) (sh X) (sh D) j
    (Order.shift_one_le hX).wk (Order.shift_one_le hD).wk hj
  have read := principal_harmonic_body_at (Γ := Δ) (sh q) (harmonicDyadicMesh (sh X) (sh D))
    (harmonicDyadicHorizon (sh X) (sh D)) j
  have row := distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _) retime
  rw [shift_principal_harmonic_data q X D]
  simpa only [A,E,Δ,sh,j,Syn.shift,subst_rowErrorNumerator,subst_rowErrorDenominator] using row

/-- The actual principal sample compares to the literal principal column
at the same factorial scale as the other character rows. -/
theorem sampled_principal_against_harmonic_row (s p y h q X D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] le y X) :
    Γ ⊢[PRAAx] distanceBounded (RetainedPrincipalMixedPerronAverage.sampledAverage q p y h)
      (principalRow s y q X D) (principalRowError p y h X D) (rowErrorDenominator p X D) := by
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let z := principalHarmonicData q M L
  let A := rowErrorNumerator p X D
  let E := rowErrorDenominator p X D
  have pos := row_error_denominator_positive p X D hX hD
  have rows := principal_harmonic_cutoff_rows p y q X D hX hD hy
  exact distance_congr (.eqRefl _) (principal_harmonic_cutoff_readback q (charClock s) X D y)
    (.eqRefl _) (.eqRefl _)
    (sampled_average_against_cutoff_sum q p y h principalHarmonicBody z A E hh pos rows)

/-- Principal smoothing and logarithm retiming, charging the latter only
for active prime powers at the cutoff. -/
def principalRetainedRowError (p y h X D : PTm n) : PTm n :=
  (h*binaryLength (y+h))*rowErrorDenominator p X D+retainedCount y*rowErrorNumerator p X D

private theorem principal_harmonic_body_inactive (q M L j : PTm n)
    (h : Γ ⊢[PRAAx] indicator j ≐ zero) :
    Γ ⊢[PRAAx] inst2 principalHarmonicBody j (principalHarmonicData q M L) ≐ qzero := by
  have bit : Γ ⊢[PRAAx] naturalPoint (indicator j) ≐ naturalPoint zero := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [h]
      using [NonprincipalExponentCoefficient.subst_naturalPoint]
  have read := principal_harmonic_body_at (Γ := Γ) q M L j
  unfold principalHarmonicCoefficient at read
  exact read.eqTrans ((qmul_congr ((qmul_congr bit (.eqRefl _)).eqTrans (qmul_zero_left _))
    (.eqRefl _)).eqTrans (qmul_zero_left _))

/-- Compare the principal sample with the literal principal column,
charging logarithm retiming only for active cutoff rows. -/
theorem sampled_principal_against_harmonic_row_retained (s p y h q X D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] le y X) :
    Γ ⊢[PRAAx] distanceBounded (RetainedPrincipalMixedPerronAverage.sampledAverage q p y h)
      (principalRow s y q X D) (principalRetainedRowError p y h X D) (rowErrorDenominator p X D) := by
  let z := principalHarmonicData q (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D)
  let A := rowErrorNumerator p X D
  let E := rowErrorDenominator p X D
  have pos := row_error_denominator_positive p X D hX hD
  have rows := principal_harmonic_cutoff_rows p y q X D hX hD hy
  refine distance_congr (.eqRefl _) (principal_harmonic_cutoff_readback q (charClock s) X D y)
    (.eqRefl _) (.eqRefl _)
    (sampled_average_against_retained_cutoff_sum q p y h principalHarmonicBody z A E hh pos (.allI (.impI ?_)))
  let j : PTm (n+1) := var 0
  let Δ := lt j (succ (Syn.shift y)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt j (succ (Syn.shift y)) := Prf.hyp0
  refine .andI (.impI (rows.allOpen.wk.impE live).wk) (.impI ?_)
  rw [shift_principal_harmonic_data q X D]
  exact principal_harmonic_body_inactive (Syn.shift q) _ _ j Prf.hyp0

private theorem literal_average_of_retiming (N P S C R A E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (retime : Γ ⊢[PRAAx] distanceBounded S P A E)
    (centered : Γ ⊢[PRAAx] distanceBounded (qadd N S) C R one) :
    Γ ⊢[PRAAx] distanceBounded (qadd N P) C (A+R*E) E := by
  have same : Γ ⊢[PRAAx] distanceBounded N N zero E :=
    GaussianRationalPowerDifference.distance_refl_zero N E hE
  have shift : Γ ⊢[PRAAx] distanceBounded (qadd N P) (qadd N S) A E :=
    distance_congr (.eqRefl _) (.eqRefl _) (zero_add A) (.eqRefl _)
      (GaussianNameArithmetic.sum_distance N N P S zero A E hE same
        (distance_symmetric _ _ _ _ hE retime))
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (congrAdd (Common.mul_one_right A) (.eqRefl _)) (Common.mul_one_right E)
    (distance_triangle _ _ _ _ _ _ _ hE (le_refl one) shift centered)

/-- On the original accepted grids, the exact aggregate consumed by the
comparator is close to the pole center with the principal row retiming paid. -/
theorem certified_report_literal_average (v n₀ y q H X D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hny : Γ ⊢[PRAAx] le n₀ y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hleft : Γ ⊢[PRAAx] leftCertificateBit q n₀ y ≐ one)
    (hord : Γ ⊢[PRAAx] reportOrdinalsAccepted n₀ y q)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) (hyX : Γ ⊢[PRAAx] le y X) :
    let h := reportHT y
    let s := nonprincipalReportObservation v q y H
    let p := RetainedPrincipalFiniteEulerSchedule.sampleClock q (reportJT q y) (reportLT n₀)
    let E := rowErrorDenominator p X D
    let R := (num 5637*count q+num 5638)*reportRadius n₀ y
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (RetainedPrincipalPoleCenter.center y h) (principalRowError p y h X D+R*E) E := by
  intro h s p E R
  have hh := (RetainedCrossedRootReportScale.report_smoothing_guards y (le_trans hn₀ hny)).andE₁
  exact literal_average_of_retiming _ _ _ _ R _ E (row_error_denominator_positive p X D hX hD)
    (sampled_principal_against_harmonic_row s p y h q X D hh hX hD hyX)
    (certified_report_character_average v n₀ y q H hn₀ hny hyn hq hqn hv hWin hH hleft hord)


/-- The literal aggregate at accepted report grids, with the finite
principal retiming charged at the exact active cutoff count. -/
theorem certified_report_literal_average_retained (v n₀ y q H X D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hny : Γ ⊢[PRAAx] le n₀ y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hleft : Γ ⊢[PRAAx] leftCertificateBit q n₀ y ≐ one)
    (hord : Γ ⊢[PRAAx] reportOrdinalsAccepted n₀ y q)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) (hyX : Γ ⊢[PRAAx] le y X) :
    let h := reportHT y
    let s := nonprincipalReportObservation v q y H
    let p := RetainedPrincipalFiniteEulerSchedule.sampleClock q (reportJT q y) (reportLT n₀)
    let E := rowErrorDenominator p X D
    let R := (num 5637*count q+num 5638)*reportRadius n₀ y
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (RetainedPrincipalPoleCenter.center y h) (principalRetainedRowError p y h X D+R*E) E := by
  intro h s p E R
  have hh := (RetainedCrossedRootReportScale.report_smoothing_guards y (le_trans hn₀ hny)).andE₁
  exact literal_average_of_retiming _ _ _ _ R _ E (row_error_denominator_positive p X D hX hD)
    (sampled_principal_against_harmonic_row_retained s p y h q X D hh hX hD hyX)
    (certified_report_character_average v n₀ y q H hn₀ hny hyn hq hqn hv hWin hH hleft hord)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronAggregate
