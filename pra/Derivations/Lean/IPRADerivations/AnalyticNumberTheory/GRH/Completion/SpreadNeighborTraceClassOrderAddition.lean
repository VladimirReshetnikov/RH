import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderLattice

/-! Addition of two integral coefficient blocks preserves the order presentation.
Unlike the multiplicative comparison, the sampled image is exactly additive at every clock. -/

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

open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsIntegerScalars (integer_one)
open TerminalVacuumCyclotomicAffineRows (affineRows affine_shape subst_affineRows)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open GaussianRationalSumAlgebra (qadd_associative shuffle_four)
open GaussianRationalCoefficientScaling (qmul_add)
open TerminalVacuumCyclotomicPrimitiveLabels (label)
open SpreadNeighborCyclotomic (binaryClock fieldFrame subst_fieldFrame)

def plus (q G K : PTm n) := affineRows G K scalarOne (cyclotomicDegree q)
ipra_subst plus [subst_affineRows,subst_scalarOne,CyclotomicProgramTable.subst_cyclotomicDegree]

theorem plus_integral (G K : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G (phi q) zero) (k : Γ ⊢[PRAAx] integerRows K (phi q) zero) :
    Γ ⊢[PRAAx] block q (plus q G K) := by
  have e := CyclotomicExactDegree.cyclotomic_degree_phi q hq
  have sh := RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr
    (.eqRefl _) e (.eqRefl _) (affine_shape G K scalarOne _)
  have i := integral_affine G K scalarOne _ (change_count e.eqSymm g) (change_count e.eqSymm k) integer_one
  exact .andI (size_of_affine _ _ _ hq) (.andI sh (change_count e i))

theorem plus_value (G H K L p a w : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] value q p a w (plus q G K) (plus q H L) ≐
      qadd (value q p a w G H) (value q p a w K L) :=
  (qadd_congr (add_observation G K p a hq)
    ((qmul_congr (.eqRefl w) (add_observation H L p a hq)).eqTrans (qmul_add _ _ _))).eqTrans
    ((qadd_associative _ _ _).eqSymm.eqTrans (shuffle_four _ _ _ _))

theorem plus_project (lower : Bool) (G H K L p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q)) :
    let P := project lower p q t r
    Γ ⊢[PRAAx] P (plus q G K) (plus q H L) ≐ qadd (P G H) (P K L) :=
  (project_eq lower _ _ p t hq hr).eqTrans
    ((plus_value G H K L p (label q r) (sample lower (binaryClock q t)) hq).eqTrans
      (qadd_congr (project_eq lower G H p t hq hr).eqSymm (project_eq lower K L p t hq hr).eqSymm))

#print axioms plus_integral
#print axioms plus_project

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
