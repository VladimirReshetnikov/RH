import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderMatrix

/-! Read the multiplicative estimate at any of the 2φ(q) embedding indices.
The two input vectors and the reduced product use exactly the same embedding matrix. -/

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

open GaussianRationalRowElimination (rowDot subst_rowDot)
open SpreadNeighborCyclotomic (fieldFrame binaryClock)
open GaussianRationalMetric (subst_distanceBounded)
open GaussianRationalHorner (subst_qmul)

def readAt (A q i G H : PTm n) := rowDot A (phi q*two) (column q G H) i

ipra_subst readAt [subst_rowDot,subst_column,phi]

theorem any_row (G H K L p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt a (phi q*two))
    (late : Γ ⊢[PRAAx] le (clock q G H K L (binaryClock q t)) p) :
    let R := readAt (fieldFrame p q (bits q H L t)) q a
    Γ ⊢[PRAAx] distanceBounded (qmul (R G H) (R K L))
      (R (constant q G H K L) (linear q G H K L)) one (unit t) := by
  intro R
  ipra_rcases lt_or_le a (phi q) as h | h with [hq,hi,late]
  · exact matrix_product false G H K L p t hq h late
  · have e := eq_add_of_le h
    have f := lt_congr e (.eqRefl _) hi
    have hr : le (phi q) a :: Γ ⊢[PRAAx] lt (monus a (phi q)) (phi q) := by ipra_le sl f
    have d := fun A X => GaussianRationalRowElimination.row_dot_congr (.eqRefl A)
      (.eqRefl (phi q*two)) (.eqRefl X) e.eqSymm
    exact distance_congr (qmul_congr (d _ _) (d _ _)) (d _ _) (.eqRefl _) (.eqRefl _)
      (matrix_product true G H K L p t hq hr late)

#print axioms any_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
