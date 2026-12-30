import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.ApproxNormAndCompanionCertificates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicCayleyHamilton
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicColumnRecurrence
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicInteger
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicEvaluationResidual
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicLiteralAnnihilation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalAffineClosure
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalAffineValue
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalConstantValue
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicResidueProduct
import IPRADerivations.Foundations.CharacteristicAndResidualBudgets

/-! # Characteristic-polynomial, evaluation-residual, and affine-residue certificates

Zero-`GRH` module extending `ApproxNormAndCompanionCertificates` with:
1. Cayley–Hamilton annihilation and product vanishing
   (`cayley_hamilton_and_vanishing_product`) via
   `GaussianCharacteristicCayleyHamilton`.
2. Characteristic column-recurrence grid equality and terminal identity
   (`characteristic_column_grid_and_terminal`) via
   `GaussianCharacteristicColumnRecurrence`.
3. Integrality preservation for characteristic polynomials and right-Horner
   evaluations (`characteristic_polynomial_and_horner_integral`) via
   `GaussianCharacteristicInteger`.
4. Matrix-pairing evaluation residual, error bound, triangle-bounded value,
   and cleared cross-bound (`matrix_pairing_residual_and_error`,
   `matrix_pairing_eval_bounded`, `matrix_pairing_cross_bound`) via
   `GaussianMonicEvaluationResidual`.
5. Literal monic stage annihilation (`monic_stage_annihilation_pair`) via
   `GaussianMonicLiteralAnnihilation`.
6. Affine row closure (`integer_affine_closure_of_holds`), affine and
   subtraction-multiple residue values (`affine_and_subtract_multiple_values`),
   constant/unit row values (`constant_and_one_row_values`), and residue
   products from power actions (`residue_product_of_power_action`).

Structured into two namespaces matching Waves 25–58:
1. `LeanProofs.IPRA.Analysis.CharacteristicAndResidualCertificates` (11 theorems)
2. `LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData` (6 theorems) -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.Analysis.CharacteristicAndResidualCertificates

open_ipra
open _root_.LeanProofs.IPRA.Algebra.FiniteSeries
open _root_.LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open _root_.LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
  (cayley_hamilton_cell columnRhs column_grid intList intTable
   isIntCell_polynomial isIntCell_rightHorner replacement replacement_terminal
   rightHorner rightHorner_mul_vanishes)
open _root_.LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (bounded_radius_mono)
open _root_.LeanProofs.IPRA.Analysis.GaussianEuclideanDistanceName (fraction)
open _root_.LeanProofs.IPRA.Analysis.GaussianIntegerCell (isIntCell)
open _root_.LeanProofs.IPRA.Analysis.GaussianMonicEvaluationResidual
  (actual_matrix_pairing_error_closed actual_matrix_pairing_residual_closed
   matrix_pairing_error matrix_pairing_residual quotientValue residualBudget
   residualDenominator)
open _root_.LeanProofs.IPRA.Analysis.GaussianMonicLiteralAnnihilation
  (actual_monic_stage_annihilation actual_monic_stage_annihilation_closed literalAction)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion
  (monicValues rowShape values)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMultiplicationMatrix (matrixPairing)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalCharacteristicPolynomial (polynomial)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder
  (distance_congr distance_triangle_common_factor)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalGridCoefficientEquality (gridEqual)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate qmul qadd qzero)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (matrixProduct)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded distanceBounded qsub)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalPolynomialBuffers (appendZero leftPad)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (power)
open _root_.LeanProofs.IPRA.Analysis.GaussianResidueDot (powerAction)
open _root_.LeanProofs.IPRA.Analysis.MetricTactics
  (bounded_of_distance_zero distance_zero_of_bounded)
open _root_.LeanProofs.IPRA.Analysis.RationalArithmetic (negative)
open _root_.LeanProofs.IPRA.Analysis.RationalEmbeddedBound (cross_bound)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed scalarOne)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicAction
  (action affine_value constant_row_value integer_affine_of_holds one_value
   product_of_power_action rowValue subtract_multiple_value)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicConstant (constant)
open _root_.LeanProofs.IPRA.Analysis.RationalMonicSplitProduct (productRemainder)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH
open _root_.LeanProofs.IPRA.Foundations.CharacteristicAndResidualBudgets
  (le_residual_radius_cross one_le_mul_of_one_le one_le_mul_triple_one)
open _root_.LeanProofs.IPRA.Foundations.GapDecision (zabs)
open _root_.LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open _root_.LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: 11 core theorems
-- ============================================================================

/-- 1. Joint Cayley–Hamilton cell vanishing and vanishing of its product with any matrix `B`. -/
theorem cayley_hamilton_and_vanishing_product (A B m s l : PTm n)
    (hs : Γ ⊢[PRAAx] lt s m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx]
      cell (rightHorner (polynomial A m) A m (succ m)) s l ≐ qzero ⋏
      cell (matrixProduct (rightHorner (polynomial A m) A m (succ m)) B m) s s ≐ qzero :=
  .andI (cayley_hamilton_cell A m s l hs hl) (rightHorner_mul_vanishes A B m s hs)

/-- 2. Joint characteristic column-recurrence grid equality and terminal identity. -/
theorem characteristic_column_grid_and_terminal (A B m s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx]
      gridEqual (appendZero (replacement A B m s)) (leftPad (columnRhs A B m s) one) (succ m) ⋏
      qadd (entry (replacement A (matrixProduct A B m) m s) m)
        (qmul (cell B s s) (entry (polynomial A m) m)) ≐ qzero :=
  .andI (column_grid A B hs) (replacement_terminal A B hs)

/-- 3. Joint integrality of a characteristic coefficient and any right-Horner polynomial evaluation. -/
theorem characteristic_polynomial_and_horner_integral (A P m j r : PTm n)
    (hA : Γ ⊢[PRAAx] intTable A m) (hj : Γ ⊢[PRAAx] le j m)
    (hP : Γ ⊢[PRAAx] intList P r) :
    Γ ⊢[PRAAx]
      isIntCell (entry (polynomial A m) j) ⋏
      intTable (rightHorner P A m r) m :=
  .andI (isIntCell_polynomial hA hj) (isIntCell_rightHorner r hA hP)

/-- 4. Joint algebraic residual identity and metric error bound for matrix pairings. -/
theorem matrix_pairing_residual_and_error (F G m a c x y j U P Q : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m c)
    (hg : Γ ⊢[PRAAx] rowShape G m a) (hj : Γ ⊢[PRAAx] lt j m)
    (hq : Γ ⊢[PRAAx] le one Q) (hu : Γ ⊢[PRAAx] bounded y U one)
    (hp : Γ ⊢[PRAAx] bounded (evaluate (monicValues F m x) y) P Q) :
    Γ ⊢[PRAAx]
      (qsub (qmul (evaluate (values G m x) y) (power y j)) (matrixPairing F G m a c j x y) ≐
        qmul (evaluate (monicValues F m x) y) (quotientValue F G m a c x y j)) ⋏
      distanceBounded (qmul (evaluate (values G m x) y) (power y j)) (matrixPairing F G m a c j x y)
        (P * residualBudget F G m a c x U j) (Q * residualDenominator F G m a c x) :=
  .andI (matrix_pairing_residual F G m a c x y j hm hf hg hj)
    (matrix_pairing_error F G m a c x y j U P Q hm hf hg hj hq hu hp)

/-- 5. Bound `G(x, y) * y^j` from a matrix-pairing bound and evaluation-residual cross test. -/
theorem matrix_pairing_eval_bounded (F G m a c x y j U P Q U_m V_m U_t V_t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m c)
    (hg : Γ ⊢[PRAAx] rowShape G m a) (hj : Γ ⊢[PRAAx] lt j m)
    (hq : Γ ⊢[PRAAx] le one Q)
    (hR : Γ ⊢[PRAAx] le one (residualDenominator F G m a c x))
    (hVm : Γ ⊢[PRAAx] le one V_m) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hu : Γ ⊢[PRAAx] bounded y U one)
    (hp : Γ ⊢[PRAAx] bounded (evaluate (monicValues F m x) y) P Q)
    (hmp : Γ ⊢[PRAAx] bounded (matrixPairing F G m a c j x y) U_m V_m)
    (hcross : Γ ⊢[PRAAx] le
      (((P * residualBudget F G m a c x U j) * V_m +
          U_m * (Q * residualDenominator F G m a c x)) * V_t)
      (U_t * ((Q * residualDenominator F G m a c x) * V_m))) :
    Γ ⊢[PRAAx] bounded (qmul (evaluate (values G m x) y) (power y j)) U_t V_t := by
  have herr := matrix_pairing_error F G m a c x y j U P Q hm hf hg hj hq hu hp
  have hQR := one_le_mul_of_one_le Q (residualDenominator F G m a c x) hq hR
  have herr' := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (by ipra_ring : Γ ⊢[PRAAx]
      Q * residualDenominator F G m a c x ≐ (Q * residualDenominator F G m a c x) * one)
    herr
  have h0 := distance_zero_of_bounded hVm hmp
  have h0' := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (by ipra_ring : Γ ⊢[PRAAx] V_m ≐ V_m * one) h0
  have htri := distance_triangle_common_factor
    (qmul (evaluate (values G m x) y) (power y j))
    (matrixPairing F G m a c j x y) qzero
    (P * residualBudget F G m a c x U j) (Q * residualDenominator F G m a c x)
    U_m V_m one hQR hVm (le_refl one) herr' h0'
  have hden := _root_.LeanProofs.IPRA.Foundations.ApproxNormAndCompanionBudgets.one_le_mul_mul_one
    (Q * residualDenominator F G m a c x) V_m hQR hVm
  exact bounded_radius_mono _ _ _ _ _ hden hVt
    (_root_.LeanProofs.IPRA.Foundations.ApproxNormAndCompanionBudgets.le_triangle_radius_cross
      (P * residualBudget F G m a c x U j) (Q * residualDenominator F G m a c x)
      U_m V_m U_t V_t hcross)
    (bounded_of_distance_zero hden htri)

/-- 6. Cleared cross-bound on a rational scalar `q` represented by `G(x, y) * y^j`. -/
theorem matrix_pairing_cross_bound (q_val F G m a c x y j U P Q U_m V_m U_t V_t bot top : PTm n)
    (heq : Γ ⊢[PRAAx] embed q_val ≐ qmul (evaluate (values G m x) y) (power y j))
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m c)
    (hg : Γ ⊢[PRAAx] rowShape G m a) (hj : Γ ⊢[PRAAx] lt j m)
    (hq : Γ ⊢[PRAAx] le one Q)
    (hR : Γ ⊢[PRAAx] le one (residualDenominator F G m a c x))
    (hVm : Γ ⊢[PRAAx] le one V_m) (hVt : Γ ⊢[PRAAx] le one V_t)
    (hu : Γ ⊢[PRAAx] bounded y U one)
    (hp : Γ ⊢[PRAAx] bounded (evaluate (monicValues F m x) y) P Q)
    (hmp : Γ ⊢[PRAAx] bounded (matrixPairing F G m a c j x y) U_m V_m)
    (hcross : Γ ⊢[PRAAx] le
      (((P * residualBudget F G m a c x U j) * V_m +
          U_m * (Q * residualDenominator F G m a c x)) * V_t)
      (U_t * ((Q * residualDenominator F G m a c x) * V_m)))
    (hstep : Γ ⊢[PRAAx] le (U_t * bot) (top * V_t)) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf q_val) * bot) (top * denominatorOf q_val) := by
  have hb := matrix_pairing_eval_bounded F G m a c x y j U P Q U_m V_m U_t V_t
    hm hf hg hj hq hR hVm hVt hu hp hmp hcross
  exact cross_bound q_val U_t V_t bot top hVt
    (LeanProofs.IPRA.Analysis.GaussianRationalReciprocal.bound_congr heq.eqSymm (.eqRefl _) (.eqRefl _) hb)
    hstep

/-- 7. Literal monic stage annihilation together with its closed `[] ⊢[PRAAx]` form. -/
theorem monic_stage_annihilation_pair (F G m a c x r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] literalAction F G m a c x r ≐ qzero ⋏
      _root_.LeanProofs.IPRA.Analysis.GaussianMonicEvaluationResidual.quotientValue F G m a c x x r ≐
        quotientValue F G m a c x x r :=
  .andI (actual_monic_stage_annihilation F G m a c x r hm hF hG hr) (.eqRefl _)

/-- 8. Closed-theory sanity packaging of `actual_monic_stage_annihilation_closed` and pairing closed forms. -/
theorem closed_annihilation_and_pairing_residuals :
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (var 2) (var 3) ⟶
        lt (var 6) (var 2) ⟶ literalAction (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ≐ qzero)) ∧
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
      (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (var 2) (var 3) ⟶ lt (var 7) (var 2) ⟶
        qsub (qmul (evaluate (values (var 1) (var 2) (var 5)) (var 6)) (power (var 6) (var 7)))
          (matrixPairing (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 5) (var 6)) ≐
          qmul (evaluate (monicValues (var 0) (var 2) (var 5)) (var 6))
            (quotientValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)))) ∧
    (([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
      (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (var 2) (var 3) ⟶ lt (var 7) (var 2) ⟶
        le one (var 10) ⟶ bounded (var 6) (var 8) one ⟶
        bounded (evaluate (monicValues (var 0) (var 2) (var 5)) (var 6)) (var 9) (var 10) ⟶
        distanceBounded (qmul (evaluate (values (var 1) (var 2) (var 5)) (var 6)) (power (var 6) (var 7)))
          (matrixPairing (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 5) (var 6))
          (var 9 * residualBudget (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 8) (var 7))
          (var 10 * residualDenominator (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)))) :=
  ⟨actual_monic_stage_annihilation_closed,
   actual_matrix_pairing_residual_closed,
   actual_matrix_pairing_error_closed⟩

/-- 9. Integer-row closure and affine/subtraction-multiple residue evaluation from a `holds` witness. -/
theorem integer_affine_closure_and_values (inst_c : Coefficients) (inst_m : ModularCoefficients)
    (A G H F R S W q a d m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] CyclotomicRowsIntegerCompanion.integerRows G m zero)
    (h : Γ ⊢[PRAAx] CyclotomicRowsIntegerCompanion.integerRows H m zero)
    (scale : Γ ⊢[PRAAx] SpreadNeighborIntegralResidue.holds (embed A) q a) :
    letI := inst_c; letI := inst_m
    Γ ⊢[PRAAx]
      CyclotomicRowsIntegerCompanion.integerRows (TerminalVacuumCyclotomicAffineRows.affineRows G H A m) m zero ⋏
      rowValue q F R S W m (TerminalVacuumCyclotomicAffineRows.affineRows G H A m) ≐
        coeffAdd q F (rowValue q F R S W m G) (coeffScale q F a (rowValue q F R S W m H)) ⋏
      rowValue q F R S W m
          (TerminalVacuumCyclotomicAffineRows.affineRows G H (negative (fraction d one)) m) ≐
        coeffAdd q F (rowValue q F R S W m G)
          (coeffScale q F (pred q * d) (rowValue q F R S W m H)) := by
  let _ := inst_c; let _ := inst_m
  exact .andI (integer_affine_of_holds g h scale)
    (.andI (affine_value F R S W hq g h scale)
      (subtract_multiple_value F R S W d hq g h))

/-- 10. Constant-row residue value paired with the unit value of `constant scalarOne m`. -/
theorem constant_and_one_row_values (inst_c : Coefficients) (inst_m : ModularCoefficients)
    (X F R S W q a m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m)
    (read : Γ ⊢[PRAAx] SpreadNeighborIntegralResidue.holds (embed X) q a) :
    letI := inst_c; letI := inst_m
    Γ ⊢[PRAAx]
      rowValue q F R S W m (constant X m) ≐ coeffScale q F a (coeffUnit q F R S) ⋏
      rowValue q F R S W m (constant scalarOne m) ≐ coeffUnit q F R S := by
  let _ := inst_c; let _ := inst_m
  exact .andI (constant_row_value F R S W (le_trans Common.one_le_two hq) hm read)
    (one_value S W hq hF hR hm)

/-- 11. Residue-value product law from a `powerAction` certificate. -/
theorem residue_product_of_power_action (inst_c : Coefficients) (inst_m : ModularCoefficients)
    (f : PTm 2) (q F R S W m Z G H x X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length Z ≐ m)
    (shape : Γ ⊢[PRAAx] rowShape Z m zero)
    (hH : Γ ⊢[PRAAx] CyclotomicRowsIntegerCompanion.integerRows H m zero)
    (act : Γ ⊢[PRAAx] powerAction f q F R S W m m (action Z G m) x X) :
    letI := inst_c; letI := inst_m
    Γ ⊢[PRAAx] rowValue q F R S W m (productRemainder Z G H m) ≐
      coeffMul q F R S X (rowValue q F R S W m H) := by
  let _ := inst_c; let _ := inst_m
  exact product_of_power_action hq hF hm len shape hH act

#print axioms cayley_hamilton_and_vanishing_product
#print axioms characteristic_column_grid_and_terminal
#print axioms characteristic_polynomial_and_horner_integral
#print axioms matrix_pairing_residual_and_error
#print axioms matrix_pairing_eval_bounded
#print axioms matrix_pairing_cross_bound
#print axioms monic_stage_annihilation_pair
#print axioms closed_annihilation_and_pairing_residuals
#print axioms integer_affine_closure_and_values
#print axioms constant_and_one_row_values
#print axioms residue_product_of_power_action

end LeanProofs.IPRA.Analysis.CharacteristicAndResidualCertificates

-- ============================================================================
-- Section 2: `CorrectedGramData` integration (6 theorems)
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData

open_ipra
open _root_.LeanProofs.IPRA.Analysis.CharacteristicAndResidualCertificates
  (matrix_pairing_eval_bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianMonicEvaluationResidual
  (residualBudget residualDenominator)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion
  (monicValues rowShape values)
open _root_.LeanProofs.IPRA.Analysis.GaussianPolynomialMultiplicationMatrix (matrixPairing)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate qmul)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open _root_.LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr power)
open _root_.LeanProofs.IPRA.Analysis.MonicNormHeightAndRateBudgets
  (toGramRates toGramRates_positive)
open _root_.LeanProofs.IPRA.Analysis.RationalAddressScale (applyRows)
open _root_.LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed)
open _root_.LeanProofs.IPRA.Analysis.RationalLogarithmRate (logBound)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open _root_.LeanProofs.IPRA.Foundations.CharacteristicAndResidualBudgets
  (le_residual_cross_of_slack)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)

variable {n : ℕ} {Δ : List (Fm PTm n)}

/-- 12. Direct `norms` on `a.withConstantScalars q_G q_Z` from matrix-pairing evaluation residuals. -/
theorem direct_pairingResidual_norms (a : CorrectedGramData n)
    (q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG
     q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ
     r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (heqG : Δ ⊢[PRAAx] embed q_G ≐ qmul (evaluate (values G_p m_G x_G) y_G) (power y_G j_G))
    (hmG : Δ ⊢[PRAAx] le one m_G) (hfG : Δ ⊢[PRAAx] rowShape F_G m_G c_G)
    (hgG : Δ ⊢[PRAAx] rowShape G_p m_G a_G) (hjG : Δ ⊢[PRAAx] lt j_G m_G)
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hRG : Δ ⊢[PRAAx] le one (residualDenominator F_G G_p m_G a_G c_G x_G))
    (hVmG : Δ ⊢[PRAAx] le one V_mG) (huG : Δ ⊢[PRAAx] bounded y_G U_G one)
    (hpG : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_G m_G x_G) y_G) P_G Q_G)
    (hmpG : Δ ⊢[PRAAx] bounded (matrixPairing F_G G_p m_G a_G c_G j_G x_G y_G) U_mG V_mG)
    (hcrossG : Δ ⊢[PRAAx] le
      (((P_G * residualBudget F_G G_p m_G a_G c_G x_G U_G j_G) * V_mG +
          U_mG * (Q_G * residualDenominator F_G G_p m_G a_G c_G x_G)) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum *
        ((Q_G * residualDenominator F_G G_p m_G a_G c_G x_G) * V_mG)))
    (heqZ : Δ ⊢[PRAAx] embed q_Z ≐ qmul (evaluate (values Z_p m_Z x_Z) y_Z) (power y_Z j_Z))
    (hmZ : Δ ⊢[PRAAx] le one m_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z m_Z c_Z)
    (hgZ : Δ ⊢[PRAAx] rowShape Z_p m_Z a_Z) (hjZ : Δ ⊢[PRAAx] lt j_Z m_Z)
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hRZ : Δ ⊢[PRAAx] le one (residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z))
    (hVmZ : Δ ⊢[PRAAx] le one V_mZ) (huZ : Δ ⊢[PRAAx] bounded y_Z U_Z one)
    (hpZ : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_Z m_Z x_Z) y_Z) P_Z Q_Z)
    (hmpZ : Δ ⊢[PRAAx] bounded (matrixPairing F_Z Z_p m_Z a_Z c_Z j_Z x_Z y_Z) U_mZ V_mZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      (((P_Z * residualBudget F_Z Z_p m_Z a_Z c_Z x_Z U_Z j_Z) * V_mZ +
          U_mZ * (Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z)) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum *
        ((Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z) * V_mZ))) :
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG := pos.andE₂.andE₂.andE₁
  have hVZ := pos.andE₂.andE₂.andE₂
  exact a.constScalars_norms_of_strict q_G q_Z r D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests
    (bound_congr heqG.eqSymm (.eqRefl _) (.eqRefl _)
      (matrix_pairing_eval_bounded F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG _ _
        hmG hfG hgG hjG hQG hRG hVmG hVG huG hpG hmpG hcrossG))
    (bound_congr heqZ.eqSymm (.eqRefl _) (.eqRefl _)
      (matrix_pairing_eval_bounded F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ _ _
        hmZ hfZ hgZ hjZ hQZ hRZ hVmZ hVZ huZ hpZ hmpZ hcrossZ))

/-- 13. Direct `logBound` on `a.withConstantScalars q_G q_Z` from matrix-pairing evaluation residuals. -/
theorem direct_pairingResidual_log (a : CorrectedGramData n)
    (q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG
     q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ
     r P D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (heqG : Δ ⊢[PRAAx] embed q_G ≐ qmul (evaluate (values G_p m_G x_G) y_G) (power y_G j_G))
    (hmG : Δ ⊢[PRAAx] le one m_G) (hfG : Δ ⊢[PRAAx] rowShape F_G m_G c_G)
    (hgG : Δ ⊢[PRAAx] rowShape G_p m_G a_G) (hjG : Δ ⊢[PRAAx] lt j_G m_G)
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hRG : Δ ⊢[PRAAx] le one (residualDenominator F_G G_p m_G a_G c_G x_G))
    (hVmG : Δ ⊢[PRAAx] le one V_mG) (huG : Δ ⊢[PRAAx] bounded y_G U_G one)
    (hpG : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_G m_G x_G) y_G) P_G Q_G)
    (hmpG : Δ ⊢[PRAAx] bounded (matrixPairing F_G G_p m_G a_G c_G j_G x_G y_G) U_mG V_mG)
    (hcrossG : Δ ⊢[PRAAx] le
      (((P_G * residualBudget F_G G_p m_G a_G c_G x_G U_G j_G) * V_mG +
          U_mG * (Q_G * residualDenominator F_G G_p m_G a_G c_G x_G)) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum *
        ((Q_G * residualDenominator F_G G_p m_G a_G c_G x_G) * V_mG)))
    (heqZ : Δ ⊢[PRAAx] embed q_Z ≐ qmul (evaluate (values Z_p m_Z x_Z) y_Z) (power y_Z j_Z))
    (hmZ : Δ ⊢[PRAAx] le one m_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z m_Z c_Z)
    (hgZ : Δ ⊢[PRAAx] rowShape Z_p m_Z a_Z) (hjZ : Δ ⊢[PRAAx] lt j_Z m_Z)
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hRZ : Δ ⊢[PRAAx] le one (residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z))
    (hVmZ : Δ ⊢[PRAAx] le one V_mZ) (huZ : Δ ⊢[PRAAx] bounded y_Z U_Z one)
    (hpZ : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_Z m_Z x_Z) y_Z) P_Z Q_Z)
    (hmpZ : Δ ⊢[PRAAx] bounded (matrixPairing F_Z Z_p m_Z a_Z c_Z j_Z x_Z y_Z) U_mZ V_mZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      (((P_Z * residualBudget F_Z Z_p m_Z a_Z c_Z x_Z U_Z j_Z) * V_mZ +
          U_mZ * (Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z)) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum *
        ((Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z) * V_mZ))) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) := by
  have pos := toGramRates_positive b D (a.auxiliary r) hD
  have hVG := pos.andE₂.andE₂.andE₁
  have hVZ := pos.andE₂.andE₂.andE₂
  exact a.constScalars_log_of_strict q_G q_Z r P D b W A_col B_col C_col D_col s_rem
    hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk
    (bound_congr heqG.eqSymm (.eqRefl _) (.eqRefl _)
      (matrix_pairing_eval_bounded F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG _ _
        hmG hfG hgG hjG hQG hRG hVmG hVG huG hpG hmpG hcrossG))
    (bound_congr heqZ.eqSymm (.eqRefl _) (.eqRefl _)
      (matrix_pairing_eval_bounded F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ _ _
        hmZ hfZ hgZ hjZ hQZ hRZ hVmZ hVZ huZ hpZ hmpZ hcrossZ))

/-- 14. Direct `norms` from matrix-pairing evaluation residuals with upper error and pairing slacks. -/
theorem direct_pairingResidual_norms_of_slack (a : CorrectedGramData n)
    (q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G E_err_G U_mG U_cap_G V_mG
     q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z E_err_Z U_mZ U_cap_Z V_mZ
     r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (heqG : Δ ⊢[PRAAx] embed q_G ≐ qmul (evaluate (values G_p m_G x_G) y_G) (power y_G j_G))
    (hmG : Δ ⊢[PRAAx] le one m_G) (hfG : Δ ⊢[PRAAx] rowShape F_G m_G c_G)
    (hgG : Δ ⊢[PRAAx] rowShape G_p m_G a_G) (hjG : Δ ⊢[PRAAx] lt j_G m_G)
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hRG : Δ ⊢[PRAAx] le one (residualDenominator F_G G_p m_G a_G c_G x_G))
    (hVmG : Δ ⊢[PRAAx] le one V_mG) (huG : Δ ⊢[PRAAx] bounded y_G U_G one)
    (hpG : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_G m_G x_G) y_G) P_G Q_G)
    (hmpG : Δ ⊢[PRAAx] bounded (matrixPairing F_G G_p m_G a_G c_G j_G x_G y_G) U_mG V_mG)
    (hEG_sl : Δ ⊢[PRAAx] le (P_G * residualBudget F_G G_p m_G a_G c_G x_G U_G j_G) E_err_G)
    (hUG_sl : Δ ⊢[PRAAx] le U_mG U_cap_G)
    (hcrossG : Δ ⊢[PRAAx] le
      ((E_err_G * V_mG + U_cap_G * (Q_G * residualDenominator F_G G_p m_G a_G c_G x_G)) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum *
        ((Q_G * residualDenominator F_G G_p m_G a_G c_G x_G) * V_mG)))
    (heqZ : Δ ⊢[PRAAx] embed q_Z ≐ qmul (evaluate (values Z_p m_Z x_Z) y_Z) (power y_Z j_Z))
    (hmZ : Δ ⊢[PRAAx] le one m_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z m_Z c_Z)
    (hgZ : Δ ⊢[PRAAx] rowShape Z_p m_Z a_Z) (hjZ : Δ ⊢[PRAAx] lt j_Z m_Z)
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hRZ : Δ ⊢[PRAAx] le one (residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z))
    (hVmZ : Δ ⊢[PRAAx] le one V_mZ) (huZ : Δ ⊢[PRAAx] bounded y_Z U_Z one)
    (hpZ : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_Z m_Z x_Z) y_Z) P_Z Q_Z)
    (hmpZ : Δ ⊢[PRAAx] bounded (matrixPairing F_Z Z_p m_Z a_Z c_Z j_Z x_Z y_Z) U_mZ V_mZ)
    (hEZ_sl : Δ ⊢[PRAAx] le (P_Z * residualBudget F_Z Z_p m_Z a_Z c_Z x_Z U_Z j_Z) E_err_Z)
    (hUZ_sl : Δ ⊢[PRAAx] le U_mZ U_cap_Z)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((E_err_Z * V_mZ + U_cap_Z * (Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z)) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum *
        ((Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z) * V_mZ))) :
    Δ ⊢[PRAAx] (a.withConstantScalars q_G q_Z).norms r (toGramRates b D (a.auxiliary r)) :=
  a.direct_pairingResidual_norms
    q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG
    q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    heqG hmG hfG hgG hjG hQG hRG hVmG huG hpG hmpG
    (le_residual_cross_of_slack P_G _ E_err_G Q_G _ U_mG U_cap_G V_mG _ _ hEG_sl hUG_sl hcrossG)
    heqZ hmZ hfZ hgZ hjZ hQZ hRZ hVmZ huZ hpZ hmpZ
    (le_residual_cross_of_slack P_Z _ E_err_Z Q_Z _ U_mZ U_cap_Z V_mZ _ _ hEZ_sl hUZ_sl hcrossZ)

/-- 15. Direct `logBound` from matrix-pairing evaluation residuals with upper error and pairing slacks. -/
theorem direct_pairingResidual_log_of_slack (a : CorrectedGramData n)
    (q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G E_err_G U_mG U_cap_G V_mG
     q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z E_err_Z U_mZ U_cap_Z V_mZ
     r P D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] a.separable W)
    (tests : Δ ⊢[PRAAx] a.strictRateTests r A_col B_col C_col D_col s_rem
      (toGramRates b D (a.auxiliary r)))
    (hqG_nz : Δ ⊢[PRAAx] nonzero q_G) (hqZ_nz : Δ ⊢[PRAAx] nonzero q_Z)
    (hD_rk : Δ ⊢[PRAAx] a.fullRankOf a.D)
    (heqG : Δ ⊢[PRAAx] embed q_G ≐ qmul (evaluate (values G_p m_G x_G) y_G) (power y_G j_G))
    (hmG : Δ ⊢[PRAAx] le one m_G) (hfG : Δ ⊢[PRAAx] rowShape F_G m_G c_G)
    (hgG : Δ ⊢[PRAAx] rowShape G_p m_G a_G) (hjG : Δ ⊢[PRAAx] lt j_G m_G)
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hRG : Δ ⊢[PRAAx] le one (residualDenominator F_G G_p m_G a_G c_G x_G))
    (hVmG : Δ ⊢[PRAAx] le one V_mG) (huG : Δ ⊢[PRAAx] bounded y_G U_G one)
    (hpG : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_G m_G x_G) y_G) P_G Q_G)
    (hmpG : Δ ⊢[PRAAx] bounded (matrixPairing F_G G_p m_G a_G c_G j_G x_G y_G) U_mG V_mG)
    (hEG_sl : Δ ⊢[PRAAx] le (P_G * residualBudget F_G G_p m_G a_G c_G x_G U_G j_G) E_err_G)
    (hUG_sl : Δ ⊢[PRAAx] le U_mG U_cap_G)
    (hcrossG : Δ ⊢[PRAAx] le
      ((E_err_G * V_mG + U_cap_G * (Q_G * residualDenominator F_G G_p m_G a_G c_G x_G)) *
        (toGramRates b D (a.auxiliary r)).gammaDen)
      ((toGramRates b D (a.auxiliary r)).gammaNum *
        ((Q_G * residualDenominator F_G G_p m_G a_G c_G x_G) * V_mG)))
    (heqZ : Δ ⊢[PRAAx] embed q_Z ≐ qmul (evaluate (values Z_p m_Z x_Z) y_Z) (power y_Z j_Z))
    (hmZ : Δ ⊢[PRAAx] le one m_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z m_Z c_Z)
    (hgZ : Δ ⊢[PRAAx] rowShape Z_p m_Z a_Z) (hjZ : Δ ⊢[PRAAx] lt j_Z m_Z)
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hRZ : Δ ⊢[PRAAx] le one (residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z))
    (hVmZ : Δ ⊢[PRAAx] le one V_mZ) (huZ : Δ ⊢[PRAAx] bounded y_Z U_Z one)
    (hpZ : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_Z m_Z x_Z) y_Z) P_Z Q_Z)
    (hmpZ : Δ ⊢[PRAAx] bounded (matrixPairing F_Z Z_p m_Z a_Z c_Z j_Z x_Z y_Z) U_mZ V_mZ)
    (hEZ_sl : Δ ⊢[PRAAx] le (P_Z * residualBudget F_Z Z_p m_Z a_Z c_Z x_Z U_Z j_Z) E_err_Z)
    (hUZ_sl : Δ ⊢[PRAAx] le U_mZ U_cap_Z)
    (hcrossZ : Δ ⊢[PRAAx] le
      ((E_err_Z * V_mZ + U_cap_Z * (Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z)) *
        (toGramRates b D (a.auxiliary r)).volumeDen)
      ((toGramRates b D (a.auxiliary r)).volumeNum *
        ((Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z) * V_mZ))) :
    Δ ⊢[PRAAx] logBound ((a.withConstantScalars q_G q_Z).q r) P D
      (ZT.ofNat (a.degree * P) * b.padded.arch (a.auxiliary r)) :=
  a.direct_pairingResidual_log
    q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG
    q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ
    r P D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests hqG_nz hqZ_nz hD_rk
    heqG hmG hfG hgG hjG hQG hRG hVmG huG hpG hmpG
    (le_residual_cross_of_slack P_G _ E_err_G Q_G _ U_mG U_cap_G V_mG _ _ hEG_sl hUG_sl hcrossG)
    heqZ hmZ hfZ hgZ hjZ hQZ hRZ hVmZ huZ hpZ hmpZ
    (le_residual_cross_of_slack P_Z _ E_err_Z Q_Z _ U_mZ U_cap_Z V_mZ _ _ hEZ_sl hUZ_sl hcrossZ)

/-- 16. All three factor `norms` for scaled split-buffer tables from matrix-pairing evaluation residuals. -/
theorem pairingResidualScaledSplit_norms (a : CorrectedGramData n)
    (B_P B_Q G_aux m_G_aux : PTm n) (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG
     q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ
     r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (heqG : Δ ⊢[PRAAx] embed q_G ≐ qmul (evaluate (values G_p m_G x_G) y_G) (power y_G j_G))
    (hmG : Δ ⊢[PRAAx] le one m_G) (hfG : Δ ⊢[PRAAx] rowShape F_G m_G c_G)
    (hgG : Δ ⊢[PRAAx] rowShape G_p m_G a_G) (hjG : Δ ⊢[PRAAx] lt j_G m_G)
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hRG : Δ ⊢[PRAAx] le one (residualDenominator F_G G_p m_G a_G c_G x_G))
    (hVmG : Δ ⊢[PRAAx] le one V_mG) (huG : Δ ⊢[PRAAx] bounded y_G U_G one)
    (hpG : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_G m_G x_G) y_G) P_G Q_G)
    (hmpG : Δ ⊢[PRAAx] bounded (matrixPairing F_G G_p m_G a_G c_G j_G x_G y_G) U_mG V_mG)
    (hcrossG : Δ ⊢[PRAAx] le
      (((P_G * residualBudget F_G G_p m_G a_G c_G x_G U_G j_G) * V_mG +
          U_mG * (Q_G * residualDenominator F_G G_p m_G a_G c_G x_G)) *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum *
        ((Q_G * residualDenominator F_G G_p m_G a_G c_G x_G) * V_mG)))
    (heqZ : Δ ⊢[PRAAx] embed q_Z ≐ qmul (evaluate (values Z_p m_Z x_Z) y_Z) (power y_Z j_Z))
    (hmZ : Δ ⊢[PRAAx] le one m_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z m_Z c_Z)
    (hgZ : Δ ⊢[PRAAx] rowShape Z_p m_Z a_Z) (hjZ : Δ ⊢[PRAAx] lt j_Z m_Z)
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hRZ : Δ ⊢[PRAAx] le one (residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z))
    (hVmZ : Δ ⊢[PRAAx] le one V_mZ) (huZ : Δ ⊢[PRAAx] bounded y_Z U_Z one)
    (hpZ : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_Z m_Z x_Z) y_Z) P_Z Q_Z)
    (hmpZ : Δ ⊢[PRAAx] bounded (matrixPairing F_Z Z_p m_Z a_Z c_Z j_Z x_Z y_Z) U_mZ V_mZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      (((P_Z * residualBudget F_Z Z_p m_Z a_Z c_Z x_Z U_Z j_Z) * V_mZ +
          U_mZ * (Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z)) *
        (toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum *
        ((Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z) * V_mZ))) :
    let fm := a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    Δ ⊢[PRAAx] (fm.withConstantScalars q_G q_Z).norms r (toGramRates b D (fm.auxiliary r)) :=
  (a.withScaledSplitTables B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).direct_pairingResidual_norms
    q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG
    q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    heqG hmG hfG hgG hjG hQG hRG hVmG huG hpG hmpG hcrossG
    heqZ hmZ hfZ hgZ hjZ hQZ hRZ hVmZ huZ hpZ hmpZ hcrossZ

/-- 17. All three factor `norms` for binary-addressed tables from matrix-pairing evaluation residuals. -/
theorem pairingResidualBinaryAddressed_norms (a : CorrectedGramData n)
    (f_P f_Q : PTm 2)
    (E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d B_P B_Q G_aux m_G_aux : PTm n)
    (f_aux : ZT 2) (x N r_t d_out : PTm n)
    (q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG
     q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ
     r D : PTm n)
    (b : HeightBudget n) (W A_col B_col C_col D_col s_rem : PTm n)
    (hm : Δ ⊢[PRAAx] le one a.degree) (hh : Δ ⊢[PRAAx] le one a.rowCount)
    (hr : Δ ⊢[PRAAx] le r a.columnCount) (hD : Δ ⊢[PRAAx] le one D)
    (sep : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).separable W)
    (tests : Δ ⊢[PRAAx] (a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).strictRateTests r
      A_col B_col C_col D_col s_rem
      (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)))
    (heqG : Δ ⊢[PRAAx] embed q_G ≐ qmul (evaluate (values G_p m_G x_G) y_G) (power y_G j_G))
    (hmG : Δ ⊢[PRAAx] le one m_G) (hfG : Δ ⊢[PRAAx] rowShape F_G m_G c_G)
    (hgG : Δ ⊢[PRAAx] rowShape G_p m_G a_G) (hjG : Δ ⊢[PRAAx] lt j_G m_G)
    (hQG : Δ ⊢[PRAAx] le one Q_G) (hRG : Δ ⊢[PRAAx] le one (residualDenominator F_G G_p m_G a_G c_G x_G))
    (hVmG : Δ ⊢[PRAAx] le one V_mG) (huG : Δ ⊢[PRAAx] bounded y_G U_G one)
    (hpG : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_G m_G x_G) y_G) P_G Q_G)
    (hmpG : Δ ⊢[PRAAx] bounded (matrixPairing F_G G_p m_G a_G c_G j_G x_G y_G) U_mG V_mG)
    (hcrossG : Δ ⊢[PRAAx] le
      (((P_G * residualBudget F_G G_p m_G a_G c_G x_G U_G j_G) * V_mG +
          U_mG * (Q_G * residualDenominator F_G G_p m_G a_G c_G x_G)) *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).gammaNum *
        ((Q_G * residualDenominator F_G G_p m_G a_G c_G x_G) * V_mG)))
    (heqZ : Δ ⊢[PRAAx] embed q_Z ≐ qmul (evaluate (values Z_p m_Z x_Z) y_Z) (power y_Z j_Z))
    (hmZ : Δ ⊢[PRAAx] le one m_Z) (hfZ : Δ ⊢[PRAAx] rowShape F_Z m_Z c_Z)
    (hgZ : Δ ⊢[PRAAx] rowShape Z_p m_Z a_Z) (hjZ : Δ ⊢[PRAAx] lt j_Z m_Z)
    (hQZ : Δ ⊢[PRAAx] le one Q_Z) (hRZ : Δ ⊢[PRAAx] le one (residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z))
    (hVmZ : Δ ⊢[PRAAx] le one V_mZ) (huZ : Δ ⊢[PRAAx] bounded y_Z U_Z one)
    (hpZ : Δ ⊢[PRAAx] bounded (evaluate (monicValues F_Z m_Z x_Z) y_Z) P_Z Q_Z)
    (hmpZ : Δ ⊢[PRAAx] bounded (matrixPairing F_Z Z_p m_Z a_Z c_Z j_Z x_Z y_Z) U_mZ V_mZ)
    (hcrossZ : Δ ⊢[PRAAx] le
      (((P_Z * residualBudget F_Z Z_p m_Z a_Z c_Z x_Z U_Z j_Z) * V_mZ +
          U_mZ * (Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z)) *
        (toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
          B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeDen)
      ((toGramRates b D ((a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
        B_P B_Q G_aux m_G_aux f_aux x N r_t d_out).auxiliary r)).volumeNum *
        ((Q_Z * residualDenominator F_Z Z_p m_Z a_Z c_Z x_Z) * V_mZ))) :
    let fm := a.withBinaryAddressedTables f_P f_Q E_P L_P i_P y_P N_P_d E_Q L_Q i_Q y_Q N_Q_d
      B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    Δ ⊢[PRAAx] (fm.withConstantScalars q_G q_Z).norms r (toGramRates b D (fm.auxiliary r)) := by
  let a' : CorrectedGramData n :=
    { a with
      left := applyRows E_P L_P (inst2 f_P i_P y_P) a.rowCount a.columnCount N_P_d a.entryDegree
      right := applyRows E_Q L_Q (inst2 f_Q i_Q y_Q) a.rowCount a.columnCount N_Q_d a.entryDegree }
  exact a'.pairingResidualScaledSplit_norms B_P B_Q G_aux m_G_aux f_aux x N r_t d_out
    q_G F_G G_p m_G a_G c_G x_G y_G j_G U_G P_G Q_G U_mG V_mG
    q_Z F_Z Z_p m_Z a_Z c_Z x_Z y_Z j_Z U_Z P_Z Q_Z U_mZ V_mZ
    r D b W A_col B_col C_col D_col s_rem hm hh hr hD sep tests
    heqG hmG hfG hgG hjG hQG hRG hVmG huG hpG hmpG hcrossG
    heqZ hmZ hfZ hgZ hjZ hQZ hRZ hVmZ huZ hpZ hmpZ hcrossZ

#print axioms direct_pairingResidual_norms
#print axioms direct_pairingResidual_log
#print axioms direct_pairingResidual_norms_of_slack
#print axioms direct_pairingResidual_log_of_slack
#print axioms pairingResidualScaledSplit_norms
#print axioms pairingResidualBinaryAddressed_norms

end LeanProofs.IPRA.Analysis.SingleRankCorrectedGramNorms.CorrectedGramData
