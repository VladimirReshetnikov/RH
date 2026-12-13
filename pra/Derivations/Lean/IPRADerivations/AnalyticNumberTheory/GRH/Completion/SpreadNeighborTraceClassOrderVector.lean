import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicVandermondeEval

/-! Read the two descending monic-remainder arrays in ascending
power order. Appending the two vectors gives the coefficient
column for the square embedding table. -/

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

def ascending (G m : PTm n) :=
  TerminalVacuumCyclotomicVandermondeEval.coefficients (coefficients G m) m

def column (q G H : PTm n) := append (ascending G (phi q)) (ascending H (phi q))

def address (G m p P a : PTm n) := data (coefficients G m) (pred m) p P a

ipra_subst ascending [TerminalVacuumCyclotomicVandermondeEval.subst_coefficients,coefficients,
  GaussianPolynomialMonicCompanion.subst_values,RationalRowSpanGaussianEmbedding.subst_matrix,
  RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero]
ipra_subst column [subst_ascending,phi]
ipra_subst address [subst_data,coefficients,GaussianPolynomialMonicCompanion.subst_values,
  RationalRowSpanGaussianEmbedding.subst_matrix,RationalGaussianEmbedding.subst_embed,
  RationalGaussianEmbedding.subst_scalarZero]

theorem size (G m : PTm n) : Γ ⊢[PRAAx] length (ascending G m) ≐ m := sequence_length _ _ _

theorem column_size (q G H : PTm n) :
    Γ ⊢[PRAAx] length (column q G H) ≐ phi q*two :=
  (LeanProofs.IPRA.Foundations.SequenceComposition.append_length _ _).eqTrans
    ((congrAdd (size G _) (size H _)).eqTrans (by ipra_ring))

theorem column_left (G H : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] entry (column q G H) i ≐ coefficient (coefficients G (phi q)) (pred (phi q)) i :=
  (append_left (lt_congr (.eqRefl _) (size G _).eqSymm hi)).eqTrans
    (TerminalVacuumCyclotomicVandermondeEval.coefficient_at _ _ _ hi)

theorem column_right (G H : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] entry (column q G H) (phi q+i) ≐ coefficient (coefficients H (phi q)) (pred (phi q)) i :=
  (entry_congr (.eqRefl _) (congrAdd (size G _).eqSymm (.eqRefl i))).eqTrans
    ((append_right (lt_congr (.eqRefl _) (size H _).eqSymm hi)).eqTrans
      (TerminalVacuumCyclotomicVandermondeEval.coefficient_at _ _ _ hi))

theorem observation_sum (G p a : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] observation q p a G ≐
      GaussianRationalFiniteSum.sum body (phi q) (address G (phi q) p q a) := by
  have e := CyclotomicExactDegree.cyclotomic_degree_phi q hq
  have m := CyclotomicCompositeValues.phi_degree_positive q hq
  have read : Γ ⊢[PRAAx] address G (cyclotomicDegree q) p q a ≐ address G (phi q) p q a := by
    ipra_congr (address (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl G,e,.eqRefl p,.eqRefl q,.eqRefl a] using [subst_address]
  exact sum_index_congr body ((Common.pos_of_one_le m).eqSymm.eqTrans e) read

#print axioms column_size
#print axioms observation_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
