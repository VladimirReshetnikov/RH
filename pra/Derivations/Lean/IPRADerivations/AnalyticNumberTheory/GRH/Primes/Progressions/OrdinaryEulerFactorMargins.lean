import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionFactorialLog
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerRealWeight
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
open GaussianRationalMetric (bounded distanceBounded qsub qnegative qnegative_canonical)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right qadd_commutative)
open GaussianRationalReciprocal (qone bound_congr bounded_negative)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalFiniteLowerProduct (factorsLower)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianEulerCorrection (correctionRows factor_at factor_inactive factor_active mask_cases active_prime)
open OrdinaryInvolutionFactorialLog (factorMargins)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelEulerFactorName (name_at_literal_factor)
open OrdinaryEulerRealWeight (retained_weight_bound principal_weight_bound)
open GeneratedExponentTables (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le!
private theorem three_le_four : Γ ⊢[PRAAx] le (num 3 : PTm n) (num 4 : PTm n) := by ipra_le!

private theorem correction_near_unit (w : PTm n) (hw : Γ ⊢[PRAAx] bounded w (num 3) (num 4)) :
    Γ ⊢[PRAAx] distanceBounded (qsub qone w) qone (num 3) (num 4) := by
  have read : Γ ⊢[PRAAx] qsub (qsub qone w) qone ≐ qnegative w := by
    change Γ ⊢[PRAAx] qadd (qadd qone (qnegative w)) (qnegative qone) ≐ qnegative w
    exact (qadd_congr (qadd_commutative _ _) (.eqRefl _)).eqTrans
      ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
        ((qadd_congr (.eqRefl _) (GaussianCoefficientNormOrder.qsub_self qone)).eqTrans
          (qadd_zero_right _ (qnegative_canonical w))))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ one_le_four hw)

private theorem factor_margin (Q Z i : PTm n)
    (live : Γ ⊢[PRAAx] inst2 eB i Q ≐ one ⟶ distanceBounded (qsub qone (entry Z i)) qone (num 3) (num 4)) :
    Γ ⊢[PRAAx] lower (inst2 correctionRows i (pairT Q Z)) one (num 4) := by
  let z := inst2 correctionRows i (pairT Q Z)
  have near : Γ ⊢[PRAAx] distanceBounded z qone (num 3) (num 4) := by
    ipra_rcases (mask_cases Q i) as off | on with [live]
    · have read := (factor_at Q Z i).eqTrans (factor_inactive Q i (entry Z i) off)
      exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_radius_mono_same one_le_four (zero_le _) (distance_refl_zero qone (num 4) one_le_four))
    · have read := (factor_at Q Z i).eqTrans (factor_active Q i (entry Z i) on)
      exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (live.impE on)
  exact lower_congr (.eqRefl _) (Common.monus_of_eq (by ipra_ring)) (.eqRefl _)
    (GaussianRationalLowerPerturbation.lower_near_unit z (num 3) (num 4) one_le_four three_le_four near)

/-- A phase precision of sixteen in the table clock pays for
the half-unit slack in every retained prime sample. -/
theorem retained_margins (s q m o a b den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hs : Γ ⊢[PRAAx] le (num 16) s) :
    Γ ⊢[PRAAx] factorMargins (q*m) (ChangedLevelNamedFactorTable.table s q m o a b zero zero den) (num 4) := by
  unfold factorMargins factorsLower
  ipra_enter [hi] with [hq, ho, hb, ha, hden, hs] using [ChangedLevelNamedFactorTable.subst_table, subst_count]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Q := sh q*sh m
  let Z := ChangedLevelNamedFactorTable.table (sh s) (sh q) (sh m) (sh o) (sh a) (sh b)
    zero zero (sh den)
  apply factor_margin Q Z i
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
  have cap := bounded_radius_mono _ _ _ _ _ (positive_product _ _ Common.one_le_two hOne)
    one_le_four (mul_le_mul_left (num 3) (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two hTwo))) paid
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (correction_near_unit _ cap)

/-- All active factors in the actual principal table have the same
quarter margin. This table uses its original root and phase clocks. -/
theorem principal_margins (q m K c a b den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] factorMargins (q*m) (PrincipalPrimeFactorTable.table q m K c a b zero zero den) (num 4) := by
  unfold factorMargins factorsLower
  ipra_enter [hi] with [hb, ha, hden] using [PrincipalPrimeFactorTable.subst_table]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Q := sh q*sh m
  let Z := PrincipalPrimeFactorTable.table (sh q) (sh m) (sh K) (sh c) (sh a) (sh b) zero zero (sh den)
  apply factor_margin Q Z i
  ipra_enter [live] with [hi, hb, ha, hden]
  have hTwo := active_prime Q i live
  have hOne := le_trans Common.one_le_two hTwo
  have read := PrincipalPrimeFactorTable.at_prime (sh q) (sh m) (sh K) (sh c) (sh a) (sh b)
    zero zero (sh den) i (Order.le_of_lt_succ hi)
  have cap := principal_weight_bound (sh q) (sh K) (sh c) (sh a) (sh b) (sh den) i hOne hb ha hden
  let Δ := (inst2 eB i Q ≐ one) :: lt i (succ Q) :: Γ.map Fm.shift
  have paid : Δ ⊢[PRAAx] bounded (entry Z i) (num 3) (num 4) :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ hOne one_le_four
        (le_congr (one_mul _).eqSymm (.eqRefl _)
          (le_trans (by ipra_le! : Δ ⊢[PRAAx] le (num 4) (num 3*two)) (mul_le_mul_left (num 3) hTwo))) cap)
  exact correction_near_unit _ paid

#print axioms retained_margins
#print axioms principal_margins

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerFactorMargins
