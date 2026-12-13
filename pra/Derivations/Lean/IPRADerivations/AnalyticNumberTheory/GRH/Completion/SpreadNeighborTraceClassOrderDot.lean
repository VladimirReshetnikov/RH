import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderTerms

/-! Read a quadratic order observation directly as an embedding matrix row applied to the two coefficient blocks. -/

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

open GaussianRationalFiniteProduct (offset_at)
open SpreadNeighborCyclotomic (subst_binaryClock)

def project (lower : Bool) (p q t r G H : PTm n) :=
  rowDot (fieldFrame p q t) (phi q*two) (column q G H) (row lower q r)

theorem project_eq (lower : Bool) (G H p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q)) :
    Γ ⊢[PRAAx] project lower p q t r G H ≐
      value q p (label q r) (sample lower (binaryClock q t)) G H := by
  let X := dotData (fieldFrame p q t) (column q G H) (row lower q r)
  let w := sample lower (binaryClock q t)
  let d := phi q
  refine (sum_index_congr dotBody (by ipra_ring : Γ ⊢[PRAAx] d*two ≐ d+d)
    (.eqRefl X)).eqTrans ((GaussianRationalMatrixFiniteSums.sum_split dotBody d d X).eqTrans (qadd_congr ?_ ?_))
  · refine Prf.eqTrans ?_ (observation_sum G p (label q r) hq).eqSymm
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [hi] with [hq,hr] using [X,d,subst_fieldFrame,subst_dotData,subst_column,subst_row,
      subst_address,subst_label,phi]
    exact first_term lower _ _ _ _ hq hr hi
  · refine Prf.eqTrans ?_ (qmul_congr (.eqRefl w) (observation_sum H p (label q r) hq).eqSymm)
    refine Prf.eqTrans ?_ (sum_multiply body _ _ _)
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [hi] with [hq,hr] using [X,d,w,subst_fieldFrame,subst_dotData,subst_column,subst_row,
      subst_address,subst_label,subst_sample,subst_binaryClock,phi]
    exact (offset_at dotBody _ _ _).eqTrans
      ((last_term lower _ _ _ _ hq hr hi).eqTrans (multiply_body_at body _ _ _).eqSymm)

#print axioms project_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
