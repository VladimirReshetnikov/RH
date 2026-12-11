import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionFactorialLog
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerRealWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskNormLogLinearFold
import IPRADerivations.Core.LogicTactics

/-! Uniform reciprocal margins on the actual real-axis correction
factors, with the exact original table masks and sample clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerFactorMargins

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative qnegative_canonical qsub_canonical)
open GaussianRationalHorner (canonical canonical_congr qadd positive_product)
open GaussianRationalSyntheticDivision (qadd_congr qone_canonical)
open GaussianReciprocalHorner (qadd_zero_right qadd_commutative)
open GaussianRationalReciprocal (qone bound_congr bounded_negative)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalFiniteLowerProduct (factorsLower)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianEulerCorrection (correctionRows factor_at factor_inactive factor_active mask_cases active_prime)
open OrdinaryInvolutionFactorialLog (factorMargins factorLogSum)
open CountedDiskNormLogLinearFold (nearRows linearSum sum_linear)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelEulerFactorName (name_at_literal_factor)
open OrdinaryEulerRealWeight (retained_weight_bound principal_weight_bound)
open GeneratedExponentTables (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le!
private theorem three_le_four : Γ ⊢[PRAAx] le (num 3 : PTm n) (num 4 : PTm n) := by ipra_le!

private theorem correction_near_unit (w C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] bounded w C D) :
    Γ ⊢[PRAAx] distanceBounded (qsub qone w) qone C D := by
  have read : Γ ⊢[PRAAx] qsub (qsub qone w) qone ≐ qnegative w := by
    change Γ ⊢[PRAAx] qadd (qadd qone (qnegative w)) (qnegative qone) ≐ qnegative w
    exact (qadd_congr (qadd_commutative _ _) (.eqRefl _)).eqTrans
      ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
        ((qadd_congr (.eqRefl _) (GaussianCoefficientNormOrder.qsub_self qone)).eqTrans
          (qadd_zero_right _ (qnegative_canonical w))))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ hD hw)

private theorem active_distances (w i : PTm n) (hi : Γ ⊢[PRAAx] le two i)
    (hw : Γ ⊢[PRAAx] bounded w (num 3) (two*i)) :
    Γ ⊢[PRAAx] distanceBounded (qsub qone w) qone (num 3) (num 4) ⋏
      distanceBounded (qsub qone w) qone (num 3) (succ (succ i)) := by
  have hOne := le_trans Common.one_le_two hi
  have near := correction_near_unit w (num 3) (two*i) (positive_product _ _ Common.one_le_two hOne) hw
  have fourth : Γ ⊢[PRAAx] le (num 4) (two*i) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two hi)
  have index : Γ ⊢[PRAAx] le (succ (succ i)) (two*i) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left i hi)
  exact .andI (distance_radius_mono_den one_le_four fourth near)
    (distance_radius_mono_den (Common.one_le_succ _) index near)

private theorem factor_near (Q Z i : PTm n)
    (live : Γ ⊢[PRAAx] inst2 eB i Q ≐ one ⟶
      distanceBounded (qsub qone (entry Z i)) qone (num 3) (num 4) ⋏
        distanceBounded (qsub qone (entry Z i)) qone (num 3) (succ (succ i))) :
    let z := inst2 correctionRows i (pairT Q Z)
    Γ ⊢[PRAAx] canonical z ⋏ distanceBounded z qone (num 3) (num 4) ⋏
      distanceBounded z qone (num 3) (succ (succ i)) := by
  intro z
  ipra_rcases (mask_cases Q i) as off | on with [live]
  · have read := (factor_at Q Z i).eqTrans (factor_inactive Q i (entry Z i) off)
    have hn := Common.one_le_succ (Γ := (inst2 eB i Q ≐ zero) :: Γ) (succ i)
    exact .andI (canonical_congr read qone_canonical)
      (.andI (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_radius_mono_same one_le_four (zero_le _) (distance_refl_zero qone (num 4) one_le_four)))
        (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
          (distance_radius_mono_same hn (zero_le _) (distance_refl_zero qone (succ (succ i)) hn))))
  · have read := (factor_at Q Z i).eqTrans (factor_active Q i (entry Z i) on)
    have near := live.impE on
    exact .andI (canonical_congr read (qsub_canonical _ _))
      (.andI (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near.andE₁)
        (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near.andE₂))

private theorem margins_of_near (Q Z : PTm n)
    (h : Γ ⊢[PRAAx] nearRows correctionRows (succ Q) (pairT Q Z)) :
    Γ ⊢[PRAAx] factorMargins Q Z (num 4) := by
  unfold factorMargins factorsLower
  ipra_enter [hi] using [subst_pairT]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh Q)) :: Γ.map Fm.shift
  let z := inst2 correctionRows i (pairT (sh Q) (sh Z))
  have row : Δ ⊢[PRAAx] canonical z ⋏ distanceBounded z qone (num 3) (num 4) ⋏
      distanceBounded z qone (num 3) (succ (succ i)) := by
    simpa only [z, Δ, i, sh, Syn.shift, subst_pairT] using h.allOpen.wk.impE hi
  exact lower_congr (.eqRefl _) (Common.monus_of_eq (by ipra_ring)) (.eqRefl _)
    (GaussianRationalLowerPerturbation.lower_near_unit z (num 3) (num 4) one_le_four three_le_four row.andE₂.andE₁)

/-- A phase precision of sixteen in the table clock pays for
the half-unit slack in every retained prime sample. -/
theorem retained_near_rows (s q m o a b den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hs : Γ ⊢[PRAAx] le (num 16) s) :
    Γ ⊢[PRAAx] nearRows correctionRows (succ (q*m))
      (pairT (q*m) (ChangedLevelNamedFactorTable.table s q m o a b zero zero den)) := by
  unfold nearRows
  ipra_enter [hi] with [hq, ho, hb, ha, hden, hs] using [ChangedLevelNamedFactorTable.subst_table, subst_count]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Q := sh q*sh m
  let Z := ChangedLevelNamedFactorTable.table (sh s) (sh q) (sh m) (sh o) (sh a) (sh b)
    zero zero (sh den)
  apply factor_near Q Z i
  ipra_enter [live] with [hi, hq, ho, hb, ha, hden, hs]
  let t : PTm (n+1) := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost (sh s)
  let c := phasePrecisionFloor t
  let K := RawCharacterRealWeightAgreement.rawClock t (sh b)
  have hTwo := active_prime Q i live
  have hOne := le_trans Common.one_le_two hTwo
  have clock := le_trans hs (le_add_right (sh s) (GaussianFastValueCut.normalizer ChangedLevelEulerFactorName.cost))
  let Δ := (inst2 eB i Q ≐ one) :: lt i (succ Q) :: Γ.map Fm.shift
  have phase : Δ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock one) c := by
    unfold c RetainedCharacterDyadicRadius.phaseClock phasePrecisionFloor
    exact le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (num 526) clock)
  have read := (ChangedLevelNamedFactorTable.table_factor_at (sh s) (sh q) (sh m) (sh o) (sh a) (sh b)
      zero zero (sh den) i hi).eqTrans
    (name_at_literal_factor (sh s) (sh q) (sh o) i (sh a) (sh b) zero zero (sh den))
  have paid := retained_weight_bound (sh q) (sh o) c K t (sh a) (sh b) (sh den) i hq ho phase hOne hb ha hden
  have both := active_distances _ i hTwo paid
  exact .andI (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) both.andE₁)
    (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) both.andE₂)

/-- All active factors in the actual principal table have the same
quarter margin. This table uses its original root and phase clocks. -/
theorem principal_near_rows (q m K c a b den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] nearRows correctionRows (succ (q*m))
      (pairT (q*m) (PrincipalPrimeFactorTable.table q m K c a b zero zero den)) := by
  unfold nearRows
  ipra_enter [hi] with [hb, ha, hden] using [PrincipalPrimeFactorTable.subst_table]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Q := sh q*sh m
  let Z := PrincipalPrimeFactorTable.table (sh q) (sh m) (sh K) (sh c) (sh a) (sh b) zero zero (sh den)
  apply factor_near Q Z i
  ipra_enter [live] with [hi, hb, ha, hden]
  have hTwo := active_prime Q i live
  have hOne := le_trans Common.one_le_two hTwo
  have read := PrincipalPrimeFactorTable.at_prime (sh q) (sh m) (sh K) (sh c) (sh a) (sh b)
    zero zero (sh den) i (Order.le_of_lt_succ hi)
  have cap := principal_weight_bound (sh q) (sh K) (sh c) (sh a) (sh b) (sh den) i hOne hb ha hden
  let Δ := (inst2 eB i Q ≐ one) :: lt i (succ Q) :: Γ.map Fm.shift
  have hDen := positive_product _ _ Common.one_le_two hOne
  have pay : Δ ⊢[PRAAx] le (one*(two*i)) (num 3*i) :=
    le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_right i (by ipra_le!))
  have paid : Δ ⊢[PRAAx] bounded (entry Z i) (num 3) (two*i) :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono _ _ _ _ _ hOne hDen pay cap)
  exact active_distances _ i hTwo paid

/-- The retained correction product admits a uniform quarter margin. -/
theorem retained_margins (s q m o a b den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hs : Γ ⊢[PRAAx] le (num 16) s) :
    Γ ⊢[PRAAx] factorMargins (q*m) (ChangedLevelNamedFactorTable.table s q m o a b zero zero den) (num 4) :=
  margins_of_near _ _ (retained_near_rows s q m o a b den hq ho hb ha hden hs)

/-- The principal correction product admits the same quarter margin. -/
theorem principal_margins (q m K c a b den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] factorMargins (q*m) (PrincipalPrimeFactorTable.table q m K c a b zero zero den) (num 4) :=
  margins_of_near _ _ (principal_near_rows q m K c a b den hb ha hden)

def factorLinearSum (Q Z : PTm n) : PTm n :=
  linearSum correctionRows (succ Q) (pairT Q Z)

/-- Apply the finite logarithmic linearization to either original
correction table once its corresponding row theorem is supplied. -/
theorem correction_log_linear (p Q Z : PTm n)
    (h : Γ ⊢[PRAAx] nearRows correctionRows (succ Q) (pairT Q Z)) :
    Γ ⊢[PRAAx] distanceBounded (factorLogSum p Q Z) (factorLinearSum Q Z)
      (num 8208*num 3*num 3*GaussianCoefficientNameBounds.unit p+num 31*succ Q)
      (GaussianCoefficientNameBounds.unit p) :=
  sum_linear correctionRows p (succ Q) (pairT Q Z) h

#print axioms retained_near_rows
#print axioms principal_near_rows
#print axioms correction_log_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerFactorMargins
