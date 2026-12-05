import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootFirstHalfSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalSquareCancellation

/-! The original Machin root at exactly half a turn converges to the
literal rational minus one with an explicit finite clock. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterHalfTurnReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qsub qnegative qsub_canonical distanceBounded)
open GaussianRationalSyntheticDivision (qone qone_canonical qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSquareCancellation (difference_factorization)
open GaussianRationalLowerBounds (cancel_bounded_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootQuarterSeparation (halfTurnDenominator halfTurnPrecision)
open CharacterRootQuarterFactors (separationFactor)
open CharacterRootFirstHalfSeparation (root_sample_first_half_lower)
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open ChangedLevelPrimeIdentity (root_at_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A computed phase precision sufficient for a half-turn error at most 2^-s. -/
def halfTurnClock (H s : PTm n) : PTm n :=
  phasePrecisionFloor (s+binaryLength (cyclicProductBudget*halfTurnDenominator H)+halfTurnPrecision H)

private theorem halfDenPositive (H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one (halfTurnDenominator H) := by
  have h16 : Γ ⊢[PRAAx] le one (num 16 : PTm n) := Common.one_le_succ (num 15)
  have h2 := positive_product _ _ h16 h16
  have h4 : Γ ⊢[PRAAx] le one (separationFactor : PTm n) := positive_product _ _ h2 h2
  exact positive_product _ _ Common.one_le_two (positive_product _ _ h4 hH)

/-- The exact finite half-turn observation is within 2^-s of −1. -/
theorem half_turn_near_negative_one (p H e s : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (he : Γ ⊢[PRAAx] le one e) (heH : Γ ⊢[PRAAx] lt e H)
    (hHalf : Γ ⊢[PRAAx] e+e ≐ H)
    (hp : Γ ⊢[PRAAx] le (halfTurnClock H s) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p H e) (qnegative qone) one (unit s) := by
  let X := rootSample p H e
  let D := halfTurnDenominator H
  let C := cyclicProductBudget*D
  let u := s+binaryLength C
  let t := u+halfTurnPrecision H
  have hu : Γ ⊢[PRAAx] le (phasePrecisionFloor u) p :=
    le_trans (add_le_add_right (num 526) (le_add_right u (halfTurnPrecision H))) hp
  have hw : Γ ⊢[PRAAx] rem (e+e) H ≐ zero :=
    (div_mod_unique_at (Common.pos_of_one_le hH)
      (hHalf.eqTrans (by ipra_ring : Γ ⊢[PRAAx] H ≐ H*one+zero))
      (Order.zero_lt_of_eq_succ (Common.pos_of_one_le hH))).andE₂
  have roots : Γ ⊢[PRAAx] rootSample p H (rem (e+e) H) ≐ qone := by
    refine (Prf.eqTrans ?_ (root_at_zero p H hH))
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl H,hw] using [subst_rootSample]
  have near := distance_congr (.eqRefl _) roots (.eqRefl _) (.eqRefl _)
    (cyclic_root_product p H e e u hH heH heH hu)
  have half : Γ ⊢[PRAAx] le (two*e) H := le_congr (by ipra_ring) hHalf (le_refl (e+e))
  have sep := root_sample_first_half_lower p H e t hH he half (le_add_left _ _) hp
  have oneSq := qmul_one_right (qone : PTm n) (qone_canonical (Γ := Γ))
  have plus : Γ ⊢[PRAAx] qsub X (qnegative qone) ≐ qadd X qone :=
    qadd_congr (.eqRefl _) (GaussianDeterminantSignTransport.negative_involution _ qone_canonical)
  have factor : Γ ⊢[PRAAx] qsub (qmul X X) qone ≐ qmul (qsub X (qnegative qone)) (qsub X qone) :=
    ((qsub_congr (.eqRefl _) oneSq.eqSymm).eqTrans (difference_factorization X qone)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_congr plus.eqSymm (.eqRefl _)))
  have paid := cancel_bounded_product (qsub X (qnegative qone)) (qsub X qone)
    cyclicProductBudget (unit u) D (qsub_canonical _ _) (unit_positive u) (halfDenPositive H hH)
    sep (bound_congr factor (.eqRefl _) (.eqRefl _) near)
  have huEq : Γ ⊢[PRAAx] unit u ≐ unit s*unit (binaryLength C) := pw_add two s (binaryLength C)
  have budget : Γ ⊢[PRAAx] le (C*unit s) (one*unit u) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (huEq.eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right _ (binary_length_correct C).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive u) (unit_positive s) budget paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterHalfTurnReadback
