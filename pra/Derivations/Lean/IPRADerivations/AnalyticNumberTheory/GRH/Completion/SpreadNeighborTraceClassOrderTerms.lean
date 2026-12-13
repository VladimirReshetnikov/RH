import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderVector

/-! Read both halves of the literal embedding matrix row dot
product. The phase program multiplies the label by its exponent
in the opposite order from the Gram program. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open SpreadNeighborCyclotomic (upperRoot binaryMesh binaryRoot omega mesh_positive order_samples)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open TerminalVacuumQuadraticSpecialization (specialize normFactor)
open TerminalVacuumQuadraticCyclotomicProduct (observation remainder operandCap)
open TerminalVacuumCyclotomicComputedProduct (paidClock)
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow)
open GaussianPolynomialMonicCompanion (rowShape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a p r t : PTm n}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr append append_left append_right)
open TerminalVacuumCyclotomicMultiplication (coefficients)
open TerminalVacuumCyclotomicPrimitiveLabels (label subst_label)
open TerminalVacuumCyclotomicEvaluation (data body body_at subst_data)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowElimination (rowDot dotBody dotData dot_body_at subst_dotData)
open GaussianRationalFiniteSum (sum_index_congr sum_congr_bounded sum_multiply multiply_body_at)
open SpreadNeighborCyclotomic (fieldFrame field_quadrants upperRoot binaryClock subst_fieldFrame)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianCoefficientNameBounds (subst_unit)

variable {i : PTm n}

open TerminalVacuumCyclotomicPowers (observed)
open GaussianPolynomialDeterminantTerms (cell)

def row (lower : Bool) (q r : PTm n) := if lower then phi q + r else r

theorem subst_row {m : ℕ} (σ : Fin n → PTm m) (lower : Bool) (q r : PTm n) :
    Syn.subst σ (row lower q r) = row lower (Syn.subst σ q) (Syn.subst σ r) := by
  cases lower <;> simp [row,phi]

theorem subst_sample {m : ℕ} (σ : Fin n → PTm m) (lower : Bool) (t : PTm n) :
    Syn.subst σ (sample lower t) = sample lower (Syn.subst σ t) := by
  cases lower <;> simp [sample,GaussianRationalConjugation.subst_point,SpreadNeighborCyclotomic.subst_upperRoot]

theorem phase_read (p q r i : PTm n) :
    Γ ⊢[PRAAx] rootSample p q (rem (i*label q r) q) ≐ observed p q (label q r) i := by
  unfold observed
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl q,congrAp2 remF (mul_comm i (label q r)) (.eqRefl q)]
    using [subst_rootSample]

theorem cells (lower : Bool) (p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    let M := fieldFrame p q t
    let s := row lower q r
    let z := observed p q (label q r) i
    let w := sample lower (binaryClock q t)
    Γ ⊢[PRAAx] (cell M s i ≐ z) ⋏ (cell M s (phi q+i) ≐ qmul w z) := by
  have h := (field_quadrants p t hq hr hi).andE₂.andE₂
  have e := phase_read (Γ := Γ) p q r i
  cases lower
  · exact .andI (h.andE₁.eqTrans e) (h.andE₂.andE₂.andE₁.eqTrans (qmul_congr (.eqRefl _) e))
  · exact .andI (h.andE₂.andE₁.eqTrans e) (h.andE₂.andE₂.andE₂.eqTrans (qmul_congr (.eqRefl _) e))

theorem first_term (lower : Bool) (G H p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] inst2 dotBody i (dotData (fieldFrame p q t) (column q G H) (row lower q r)) ≐
      inst2 body i (address G (phi q) p q (label q r)) :=
  (dot_body_at _ _ _ _).eqTrans ((qmul_congr (cells lower p t hq hr hi).andE₁
    (column_left G H hi)).eqTrans ((qmul_commutative _ _).eqTrans (body_at _ _ _ _ _ _).eqSymm))

theorem last_term (lower : Bool) (G H p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q)) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] inst2 dotBody (phi q+i) (dotData (fieldFrame p q t) (column q G H) (row lower q r)) ≐
      qmul (sample lower (binaryClock q t)) (inst2 body i (address H (phi q) p q (label q r))) :=
  (dot_body_at _ _ _ _).eqTrans ((qmul_congr (cells lower p t hq hr hi).andE₂
    (column_right G H hi)).eqTrans ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
      (qmul_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans (body_at _ _ _ _ _ _).eqSymm))))

#print axioms first_term
#print axioms last_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
