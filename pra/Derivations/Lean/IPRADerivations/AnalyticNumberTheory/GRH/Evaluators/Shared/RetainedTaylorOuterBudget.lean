import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# Numeric bounds for the retained Taylor outer-disk comparison

The original term-count budget pays the initial retained-cycle clock.
The report magnitude covers the resulting scaled coefficient estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (pw_two_lt)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootComplement (complementProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootQuarterFactors (separationFactor)
open CharacterRootQuarterProduct (fourthPowerBudget)
open CharacterRootQuarterSeparation (halfTurnDenominator)
open CharacterRootSeparation (separationDenominator)
open GaussianFactorBudget (power_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRationalHorner (positive_product)
open QuarticTaylorBudgets
  (anchor_positive coefficientPrecisionFor strictBinaryLength strictBinaryLength_positive termCountFor)
open QuarticTaylorCoefficientProgram (anchor)
open RawExponentTableProgram (totientT)
open RetainedCharacterDyadicCycle (cyclePrecision)
open RetainedTaylorDegreeBudget (blockSize magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def rowRadius : PTm n := pw (num 3) (num 8)
private def radix : PTm n := pw two (num 13)
private def termBudget (q J : PTm n) : PTm n := two*magnitude q J*blockSize J

private theorem row_radius_succ_le : Γ ⊢[PRAAx] le ((rowRadius : PTm n)+one) radix := by
  unfold rowRadius radix
  have h₃ : Γ ⊢[PRAAx] pw (num 3) (num 8) ≐ num 6561 := pw_numeral 3 8
  have h₂ : Γ ⊢[PRAAx] pw two (num 13) ≐ num 8192 := pw_numeral 2 13
  ipra_le! with [h₃, h₂]

private theorem radix_positive : Γ ⊢[PRAAx] le one (radix : PTm n) := by
  unfold radix
  ipra_pos

private theorem twice_radix_le_anchor (J : PTm n) : Γ ⊢[PRAAx] le (two*radix) (anchor J) := by
  have h₄ := pw_le_pw two (show Γ ⊢[PRAAx] le (num 4) (J+num 12) by ipra_le!)
  have h₁ : Γ ⊢[PRAAx] pw two (num 4) ≐ pw (num 4) two := by ipra_pow_eq
  have h₂ : Γ ⊢[PRAAx] two*radix ≐ pw two (num 10)*pw two (num 4) := by
    unfold radix
    ipra_pow_eq
  unfold anchor
  ipra_le! with [h₁, h₂, mul_le_mul_left (pw two (num 10)) h₄]

private theorem radix_le_anchor (J : PTm n) : Γ ⊢[PRAAx] le radix (anchor J) := by
  ipra_le! with [twice_radix_le_anchor (Γ := Γ) J]

private theorem exponent_cancel {a b : PTm n} (h : Γ ⊢[PRAAx] le (pw two a) (pw two b)) :
    Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  exact le_lt_absurd _ h.wk (pw_two_lt Prf.hyp0)

private theorem length_le (x b : PTm n) (h : Γ ⊢[PRAAx] le x (pw two b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b := by
  refine .orE (lt_or_le b (binaryLength x)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal x b Prf.hyp0) h.wk)

private theorem strict_length_success (x : PTm n) :
    Γ ⊢[PRAAx] le x (pw two (strictBinaryLength x)) :=
  le_trans (le_trans (Common.le_add_monus x one) (add_le_add_right _ Common.one_le_two))
    (binary_length_correct _).andE₁

/-- The literal coefficient precision leaves the whole observation
stage available after paying the number of live Taylor degrees. -/
theorem term_add_stage_le_precision (q J k : PTm n) :
    Γ ⊢[PRAAx] le (termCountFor q J k+k) (coefficientPrecisionFor q J k) := by
  let N := termCountFor q J k
  let X := succ N*pw (succ (anchor J)) N
  have ha : Γ ⊢[PRAAx] le two (succ (anchor J)) := Order.succ_le_succ (anchor_positive J)
  have hX : Γ ⊢[PRAAx] le (pw two N) X := by
    unfold X
    ipra_le! with [mul_le_mul_right (pw (succ (anchor J)) N) (Common.one_le_succ N), pw_le_pw N ha]
  have h := exponent_cancel (le_trans hX (strict_length_success X))
  change Γ ⊢[PRAAx] le (N+k) (succ k+strictBinaryLength X)
  ipra_le! with [h]

private theorem totient_le (q : PTm n) : Γ ⊢[PRAAx] le (totientT q) q := by
  refine le_congr (.eqRefl _) (Common.mul_one_right q)
    (sum_le_uniform_bound (L := one) LeanProofs.IPRA.AnalyticNumberTheory.Totient.totBody (.allI (.impI ?_)))
  rw [LeanProofs.IPRA.AnalyticNumberTheory.Totient.inst2_tot, show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
  exact Common.eqb_le_one _ _

private theorem product_budget_bound : Γ ⊢[PRAAx] le (productBudget : PTm n) (num 4*radix) := by
  change Γ ⊢[PRAAx] le (two*rowRadius+two) (num 4*radix)
  ipra_le! with [row_radius_succ_le (Γ := Γ)]

private theorem row_triple_bound : Γ ⊢[PRAAx] le (num 3+rowRadius : PTm n) (num 4*radix) := by
  ipra_le! with [row_radius_succ_le (Γ := Γ), radix_positive (Γ := Γ)]

private theorem fourth_budget_bound :
    Γ ⊢[PRAAx] le (fourthPowerBudget : PTm n) (num 12*radix*radix*radix) := by
  let B : PTm n := radix
  let M : PTm n := rowRadius
  have hM : Γ ⊢[PRAAx] le M B := by
    unfold M
    ipra_le! with [row_radius_succ_le (Γ := Γ)]
  have hB : Γ ⊢[PRAAx] le one B := radix_positive
  have total : Γ ⊢[PRAAx] le (M*M+M+one) (num 3*B*B) := by
    ipra_le! with [le_mul_mono hM hM, mul_le_mul_right B hB, positive_product _ _ hB hB, hM]
  change Γ ⊢[PRAAx] le (productBudget*(M*M+M+one)) (num 12*B*B*B)
  ipra_le! with [le_mul_mono product_budget_bound total]

private theorem complement_budget_bound :
    Γ ⊢[PRAAx] le (complementProductBudget : PTm n) (num 8*radix) := by
  change Γ ⊢[PRAAx] le (productBudget+(num 3+rowRadius)) (num 8*radix)
  ipra_le! with [product_budget_bound (Γ := Γ), row_triple_bound (Γ := Γ)]

private theorem row_le_cube : Γ ⊢[PRAAx] le (radix : PTm n) (radix*radix*radix) := by
  ipra_le! with [mul_le_mul_right radix (positive_product _ _ radix_positive (radix_positive (Γ := Γ)))]

private def clockCap (h : PTm n) : PTm n := (num 32*radix*radix*radix)*halfTurnDenominator h

private theorem separation_argument_bound (h : PTm n) :
    Γ ⊢[PRAAx] le ((fourthPowerBudget+two*complementProductBudget)*halfTurnDenominator h) (clockCap h) := by
  have comp : Γ ⊢[PRAAx] le (complementProductBudget : PTm n) (num 8*(radix*radix*radix)) :=
    le_trans complement_budget_bound (mul_le_mul_left (num 8) row_le_cube)
  have bound : Γ ⊢[PRAAx] le (fourthPowerBudget+two*complementProductBudget : PTm n)
      (num 32*radix*radix*radix) := by
    ipra_le! with [fourth_budget_bound (Γ := Γ), comp]
  exact mul_le_mul_right (halfTurnDenominator h) bound

private theorem cyclic_budget_bound : Γ ⊢[PRAAx] le (cyclicProductBudget : PTm n) (num 16*radix*radix) := by
  let B : PTm n := radix
  let M : PTm n := rowRadius
  have hM : Γ ⊢[PRAAx] le M B := by
    unfold M
    ipra_le! with [row_radius_succ_le (Γ := Γ)]
  have prod := le_mul_mono hM (row_triple_bound (Γ := Γ))
  have cost := le_trans (product_budget_bound (Γ := Γ))
    (mul_le_mul_left (num 4) (show Γ ⊢[PRAAx] le B (B*B) by ipra_le! with [mul_le_mul_right B (radix_positive (Γ := Γ))]))
  change Γ ⊢[PRAAx] le (productBudget+productBudget+M*(num 3+M)) (num 16*B*B)
  ipra_le! with [cost, prod]

private theorem cycle_argument_bound (q h : PTm n) :
    Γ ⊢[PRAAx] le (q*cyclicProductBudget*separationDenominator h) (q*clockCap h) := by
  have hM : Γ ⊢[PRAAx] le rowRadius radix := by ipra_le! with [row_radius_succ_le (Γ := Γ)]
  have hS := mul_le_mul_left (two*halfTurnDenominator h) hM
  change Γ ⊢[PRAAx] le (q*cyclicProductBudget*(two*halfTurnDenominator h*rowRadius)) (q*clockCap h)
  unfold clockCap
  ipra_le! with [le_mul_mono (mul_le_mul_left q cyclic_budget_bound) hS]

private theorem clock_cap_le_term_budget (q J : PTm n) {h : PTm n}
    (hh : Γ ⊢[PRAAx] le h q) : Γ ⊢[PRAAx] le (clockCap h) (termBudget q J) := by
  let A := anchor J
  let α : PTm n := two*radix
  have ha : Γ ⊢[PRAAx] le α A := twice_radix_le_anchor J
  have hsq := le_mul_mono (le_trans ha (le_succ_self A)) (le_trans ha (le_succ_self A))
  have h₁ : Γ ⊢[PRAAx] pw two (num 11) ≐ num 2048 := pw_numeral 2 11
  have h₂ : Γ ⊢[PRAAx] pw two (num 7) ≐ num 128 := pw_numeral 2 7
  have h₃ := Common.pw_two (Γ := Γ) (succ A)
  have eq : Γ ⊢[PRAAx] termBudget q J ≐ two*(num 2048*succ q*(succ A*succ A))*(num 128*A) :=
    congrMul (congrMul (.eqRefl _) (congrMul (congrMul h₁ (.eqRefl _)) h₃)) (congrMul h₂ (.eqRefl _))
  have mono := le_mul_mono (mul_le_mul_left two
    (le_mul_mono (mul_le_mul_left (num 2048) (le_trans hh (le_succ_self q))) hsq))
    (mul_le_mul_left (num 128) ha)
  exact le_congr (by unfold clockCap halfTurnDenominator separationFactor; dsimp only [α]; ipra_ring)
    eq.eqSymm mono

private theorem modulus_le_term_budget (q J : PTm n) : Γ ⊢[PRAAx] le q (termBudget q J) := by
  let A := anchor J
  have hA := anchor_positive (Γ := Γ) J
  have h₁ : Γ ⊢[PRAAx] le one (pw two (num 11)) := by ipra_pos
  have h₂ : Γ ⊢[PRAAx] le one (pw (succ A) two) := by ipra_pos
  have h₃ : Γ ⊢[PRAAx] le one (pw two (num 7)*A) := by ipra_pos with [hA]
  have hm := le_mul_mono (le_mul_mono h₁ (le_succ_self q)) h₂
  unfold termBudget magnitude blockSize
  ipra_le! with [le_mul_mono (le_mul_mono Common.one_le_two hm) h₃]

/-- The fixed cycle overhead fits in the literal count of Taylor terms. -/
theorem cycle_floor_le_term_count (q J k : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) (termCountFor q J k) := by
  let X := termBudget q J
  let b := strictBinaryLength X
  let h := totientT q
  let s := (fourthPowerBudget+two*complementProductBudget)*halfTurnDenominator h
  let c := q*cyclicProductBudget*separationDenominator h
  have hX : Γ ⊢[PRAAx] le X (pw two b) := strict_length_success X
  have cap := clock_cap_le_term_budget (Γ := Γ) q J (totient_le q)
  have sclock := length_le s b (le_trans (separation_argument_bound h) (le_trans cap hX))
  have cyc := le_trans (cycle_argument_bound q h) (le_mul_mono (modulus_le_term_budget q J) cap)
  have cclock := length_le c (b+b) (le_trans cyc
    (le_congr (.eqRefl _) (pw_add two b b).eqSymm (le_mul_mono hX hX)))
  have hb : Γ ⊢[PRAAx] le one b := strictBinaryLength_positive X
  have clock : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) (num 529*b) := by
    change Γ ⊢[PRAAx] le (binaryLength s+binaryLength c+zero+num 526) (num 529*b)
    ipra_le! with [sclock, cclock, hb]
  have block : Γ ⊢[PRAAx] le (num 529) (blockSize J) := by
    have hval : Γ ⊢[PRAAx] pw two (num 13) ≐ num 8192 := pw_numeral 2 13
    have h1 : Γ ⊢[PRAAx] le (num 529) (anchor J) := by
      have hr : Γ ⊢[PRAAx] le (num 529) radix := by
        unfold radix
        ipra_le! with [hval]
      exact le_trans hr (radix_le_anchor J)
    unfold blockSize
    ipra_le! with [mul_le_mul_right (anchor J) (power_positive (Γ := Γ) two (num 7) Common.one_le_two), h1]
  exact le_trans clock (le_mul_mono block (le_add_left b k))

/-- A single literal report coefficient precision pays the initial
retained-cycle precision for every report degree. -/
theorem cycle_floor_le_coefficient_precision (q J k : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) (coefficientPrecisionFor q J k) :=
  le_trans (cycle_floor_le_term_count q J k)
    (le_trans (le_add_right _ k) (term_add_stage_le_precision q J k))

/-- The precision from two report stages also pays the same cycle clock. -/
theorem cycle_floor_le_common_precision (q J k l : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero))
      (coefficientPrecisionFor q J k+coefficientPrecisionFor q J l) :=
  le_trans (cycle_floor_le_coefficient_precision q J k) (le_add_right _ _)

/-- The report magnitude covers the corrected outer coefficient
bound and the extra unit used to pay the raw mean. -/
theorem corrected_outer_cap_le_magnitude (q J : PTm n) :
    Γ ⊢[PRAAx] le (two*(q*(pw (num 3) (num 8)+one))*(num 514*anchor J)+one) (magnitude q J) := by
  let A := anchor J
  let U : PTm n := pw two (num 11)
  have hU : Γ ⊢[PRAAx] le one U := by
    unfold U
    ipra_pos
  have hA := anchor_positive (Γ := Γ) J
  have hRow : Γ ⊢[PRAAx] le (rowRadius+one) A := le_trans row_radius_succ_le (radix_le_anchor J)
  have e : Γ ⊢[PRAAx] U ≐ num 2048 := pw_numeral 2 11
  have hConst : Γ ⊢[PRAAx] le (two*num 514) U := by ipra_le! with [e]
  have first := le_mul_mono hConst (mul_le_mul_left q (mul_le_mul_right A hRow))
  have hone : Γ ⊢[PRAAx] le one (U*(A*A)) := positive_product _ _ hU (positive_product _ _ hA hA)
  have last : Γ ⊢[PRAAx] _ := mul_le_mul_left (U*succ q) (pw_le_pw two (le_succ_self A))
  unfold rowRadius at first
  change Γ ⊢[PRAAx] le (two*(q*(pw (num 3) (num 8)+one))*(num 514*A)+one) (U*succ q*pw (succ A) two)
  ipra_le! with [first, hone, Common.pw_two A, last]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterBudget
