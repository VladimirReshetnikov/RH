import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderIntegral

/-! Integral products return to both original coefficient blocks with exactly φ(q)
singleton integer rows each. Integrality of the relevant source entries suffices.
This is closure of the presented order and makes no maximality assertion. -/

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

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicRowsIntegerCompanion (integerRows)
open TerminalVacuumCyclotomicAffineRows (affineRows)

def block (q G : PTm n) : Fm PTm n :=
  (length G ≐ phi q) ⋏ rowShape G (phi q) zero ⋏ integerRows G (phi q) zero

theorem size_of_affine (G H A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] length (affineRows G H A (cyclotomicDegree q)) ≐ phi q :=
  (sequence_length _ _ _).eqTrans (CyclotomicExactDegree.cyclotomic_degree_phi q hq)

theorem closed (G H K L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G (phi q) zero) (h : Γ ⊢[PRAAx] integerRows H (phi q) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi q) zero) (l : Γ ⊢[PRAAx] integerRows L (phi q) zero) :
    Γ ⊢[PRAAx] block q (constant q G H K L) ⋏ block q (linear q G H K L) := by
  have m := shape G H K L hq
  have u := integral_product G H K L hq g h k l
  exact .andI (.andI (size_of_affine _ _ _ hq) (.andI m.andE₁ u.andE₁))
    (.andI (size_of_affine _ _ _ hq) (.andI m.andE₂ u.andE₂))

#print axioms closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
