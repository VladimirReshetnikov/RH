import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPowers
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.OrderTactics

/-! A uniform positive gap between distinct native phase samples.
The bound applies to every ordered pair of residue labels at one
computed clock, including the primitive evaluation nodes. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPairSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open CharacterRootComplement (complementProductBudget complementary_root_product)
open CharacterRootObservation (rootSample rootSample_canonical subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separationPrecision separation_denominator_positive root_sample_lower)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianBoundedInverseApartness (lower_under_half_error lower_near_one factor_lower)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumCyclotomicPowers (cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productDenominator (P : PTm n) := (two*cap)*separationDenominator P

def denominator (P : PTm n) := two*productDenominator P

def charge (P : PTm n) := denominator P*cyclicProductBudget+two*complementProductBudget

def bits (P : PTm n) := separationPrecision P+binaryLength (charge P)

def clock (P : PTm n) := phasePrecisionFloor (bits P)

private theorem cap_positive : Γ ⊢[PRAAx] le one (cap : PTm n) :=
  pw_one_le (Common.one_le_succ two) (num 8)

private theorem product_denominator_positive (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (productDenominator P) :=
  positive_product _ _ (positive_product _ _ (le_succ_self one) cap_positive) (separation_denominator_positive P hP)

theorem denominator_positive (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (denominator P) :=
  positive_product _ _ (le_succ_self one) (product_denominator_positive P hP)

private theorem paid (P : PTm n) : Γ ⊢[PRAAx] le (charge P) (unit (bits P)) :=
  le_trans (binary_length_correct (charge P)).andE₁ (pw_le_pw_exp (le_succ_self one) (le_add_left _ _))

private theorem phase_lower (p P r : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] le r P)
    (hp : Γ ⊢[PRAAx] le (clock P) p) : Γ ⊢[PRAAx] lower (rootSample p P r) one (two*cap) := by
  let S := rootSample p P (monus P r)
  have pay : Γ ⊢[PRAAx] le (two*complementProductBudget) (unit (bits P)) :=
    le_trans (le_add_left (two*complementProductBudget) (denominator P*cyclicProductBudget)) (paid P)
  have near := distance_radius_mono _ _ _ _ one two (unit_positive (bits P)) (le_succ_self one)
    (le_congr (mul_comm two complementProductBudget) (one_mul _).eqSymm pay)
    (complementary_root_product p P r (bits P) hP hr hp)
  have upper := root_sample_bounded p P (monus P r) hP (Common.monus_le_self P r)
  exact factor_lower (rootSample p P r) S one two cap (le_succ_self one) cap_positive (lower_near_one _ near) upper

/-- Two distinct residue phases are uniformly apart at all sufficiently
late observations. The smaller phase is subtracted from the larger. -/
theorem sample_gap (p P r s : PTm n) (hP : Γ ⊢[PRAAx] le one P) (order : Γ ⊢[PRAAx] lt r s)
    (hs : Γ ⊢[PRAAx] lt s P) (hp : Γ ⊢[PRAAx] le (clock P) p) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p P s) (rootSample p P r)) one (denominator P) := by
  let j := monus s r
  let R := rootSample p P r
  let S := rootSample p P s
  let J := rootSample p P j
  let M := unit (bits P)
  have ht := unit_positive (Γ := Γ) (bits P)
  have hr := lt_of_lt_of_le order (le_of_lt hs)
  have hj := lt_of_le_of_lt (Common.monus_le_self s r) hs
  have pos : Γ ⊢[PRAAx] le one j := Common.one_le_of_pos (AnalyticNumberTheory.Totatives.monus_pos order)
  have split : Γ ⊢[PRAAx] s ≐ r+j := eq_add_of_le (le_of_lt order)
  have index := (congrAp2 remF split.eqSymm (.eqRefl P)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le hP) hs).andE₂
  have phase : Γ ⊢[PRAAx] rootSample p P (rem (r+j) P) ≐ S := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl P,index] using [subst_rootSample]
  have nearProduct := distance_congr (.eqRefl _) phase (.eqRefl _) (.eqRefl _)
    (cyclic_root_product p P r j (bits P) hP hr hj hp)
  have same : Γ ⊢[PRAAx] qsub (qsub S R) (qsub (qmul R J) R) ≐ qsub S (qmul R J) := by ipra_gauss_eq
  have near : Γ ⊢[PRAAx] distanceBounded (qsub S R) (qsub (qmul R J) R) cyclicProductBudget M :=
    bound_congr same.eqSymm (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ ht nearProduct)
  have product : Γ ⊢[PRAAx] qsub (qmul R J) R ≐ qmul R (qsub J qone) :=
    (qsub_congr (.eqRefl _) (GaussianReciprocalHorner.qmul_one_right R (rootSample_canonical p P r)).eqSymm).eqTrans
      (multiplication_difference R J qone)
  have smallPhase := root_sample_lower p P j (bits P) hP pos hj (le_add_right _ _) hp
  have away := lower_congr product.eqSymm (one_mul one) (.eqRefl _)
    (product_lower R (qsub J qone) one (two*cap) one (separationDenominator P)
      (positive_product _ _ (le_succ_self one) cap_positive) (separation_denominator_positive P hP)
      (phase_lower p P r hP (le_of_lt hr) hp) smallPhase)
  exact lower_under_half_error _ _ _ _ _ _ (product_denominator_positive P hP) ht away near
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (le_add_right _ _) (paid P)))

#print axioms sample_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPairSeparation
