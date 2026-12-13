import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderCommon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderClosure

/-! Integral multiplication and the ordinary trace lattice on the same finite embedding
matrix. Both observables have precision 2⁻ᵗ, and the common phase clock may be taken
arbitrarily late. No choice of phases or maximal-order theorem is assumed. -/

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

open GaussianCoefficientNameBounds (subst_unit)
open GaussianRationalMetric (subst_distanceBounded)
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadNeighborCyclotomic (fieldFrame binaryClock tensorClock metricClose metric_read
  subst_metricClose subst_fieldFrame subst_binaryClock)
open GaussianRootSchedule (binaryLength)
open SpreadOrthogonalProjector (gram)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborCyclotomic (conductorLattice lattice_embeddings)

open CyclotomicRowsIntegerCompanion (integerRows)

def phase (q G H K L t : PTm n) :=
  tensorClock q (succ (bits q H L t)) + clock q G H K L (binaryClock q (succ t))

def matrix (q H L t p : PTm n) := fieldFrame p q (succ (bits q H L t))

theorem bits_paid (q H L t : PTm n) :
    Γ ⊢[PRAAx] le (unit t) (unit (bits q H L t)) :=
  le_congr (Common.mul_one_right _)
    (pw_add two t (binaryLength (price (succ (pred q)) H L))).eqSymm
    (mul_le_mul_left _ (unit_positive _))

theorem lattice_product (Y : Family) (Q : PTm 1) (x G H K L p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (late : Γ ⊢[PRAAx] le (phase (inst1 Q x) G H K L t) p)
    (g : Γ ⊢[PRAAx] integerRows G (phi (inst1 Q x)) zero)
    (h : Γ ⊢[PRAAx] integerRows H (phi (inst1 Q x)) zero)
    (k : Γ ⊢[PRAAx] integerRows K (phi (inst1 Q x)) zero)
    (l : Γ ⊢[PRAAx] integerRows L (phi (inst1 Q x)) zero) :
    let q := inst1 Q x
    let Z := conductorLattice Y Q
    let d := Z.width x
    let A := matrix q H L t p
    Γ ⊢[PRAAx] (block q (constant q G H K L) ⋏ block q (linear q G H K L)) ⋏
      compatible A q (unit t) G H K L ⋏ metricClose (gram A d d) (inst2 Z.reference zero x) d (unit t) := by
  intro q Z d A
  let s := bits q H L t
  have hp : Γ ⊢[PRAAx] le (tensorClock q (succ s)) p := le_trans (le_add_right _ _) late
  have hc : Γ ⊢[PRAAx] le (clock q G H K L (binaryClock q (succ t))) p :=
    le_trans (le_add_left _ _) late
  exact .andI (closed G H K L hq g h k l)
    (.andI (common_rows G H K L p t hq hc)
      (weaken_metric (bits_paid q H L t) (lattice_embeddings Y Q x s hq width hp)))

#print axioms lattice_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
