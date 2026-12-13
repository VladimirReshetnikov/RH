import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderRowsAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderShift

/-! Multiplication under one bounded quantifier over the whole embedding table, with
uniform clocks computed solely from the original operands and requested precision. -/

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

open SpreadNeighborCyclotomic (fieldFrame binaryClock subst_fieldFrame subst_binaryClock)
open GaussianRationalMetric (subst_distanceBounded)
open GaussianRationalHorner (subst_qmul)
open GaussianCoefficientNameBounds (subst_unit)

def test (A q U G H K L i : PTm n) : Fm PTm n :=
  distanceBounded (qmul (readAt A q i G H) (readAt A q i K L))
    (readAt A q i (constant q G H K L) (linear q G H K L)) one U

def compatible (A q U G H K L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift q)*two) ⟶ test (Syn.shift A) (Syn.shift q) (Syn.shift U)
    (Syn.shift G) (Syn.shift H) (Syn.shift K) (Syn.shift L) (var 0))

ipra_subst test [subst_distanceBounded,subst_readAt,subst_qmul,subst_constant,subst_linear]
ipra_subst compatible [Syn.subst_shift,Syn.shift_subst,subst_test,phi]

theorem all_rows (G H K L p t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (clock q G H K L (binaryClock q t)) p) :
    Γ ⊢[PRAAx] compatible (fieldFrame p q (bits q H L t)) q (unit t) G H K L := by
  unfold compatible
  ipra_enter [hi] with [hq,late] using [subst_fieldFrame,subst_clock,subst_bits,
    subst_binaryClock,subst_unit,phi]
  ipra_scope i sh Δ
  exact any_row (sh G) (sh H) (sh K) (sh L) (sh p) (sh t) hq hi late

#print axioms all_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
