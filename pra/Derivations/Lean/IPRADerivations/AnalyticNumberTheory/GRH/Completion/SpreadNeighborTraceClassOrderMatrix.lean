import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderDot

/-! The embedding matrix used in the trace estimate approximately respects multiplication
in the order Z[ω][X]/Φq. Both signs and all primitive residues use the same explicit clocks. -/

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

open TerminalVacuumCyclotomicPrimitiveLabels (label)
open SpreadNeighborCyclotomic (binaryClock embeddingCap)
open GaussianRootSchedule (binaryLength)

theorem project_at (lower : Bool) (G H p s u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q))
    (e : Γ ⊢[PRAAx] binaryClock q s ≐ u) :
    Γ ⊢[PRAAx] project lower p q s r G H ≐ value q p (label q r) (sample lower u) G H := by
  refine (project_eq lower G H p s hq hr).eqTrans ?_
  refine qadd_congr (.eqRefl _) (qmul_congr ?_ (.eqRefl _))
  ipra_congr (sample lower (var 0) : PTm 1) with [e] using [subst_sample]

theorem matrix_product (lower : Bool) (G H K L p t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q))
    (late : Γ ⊢[PRAAx] le (clock q G H K L (binaryClock q t)) p) :
    let P := project lower p q (bits q H L t) r
    Γ ⊢[PRAAx] distanceBounded (qmul (P G H) (P K L))
      (P (constant q G H K L) (linear q G H K L)) one (unit t) := by
  let b := binaryClock q t
  let s := bits q H L t
  let u := bits q H L b
  have e : Γ ⊢[PRAAx] binaryClock q s ≐ u := by
    exact (add_assoc _ _ _).eqTrans ((congrAdd (.eqRefl _) (add_comm _ _)).eqTrans
      (add_assoc _ _ _).eqSymm)
  have read := fun A B => project_at lower A B p s u hq hr e
  have cost : Γ ⊢[PRAAx] le (unit t) (unit b) :=
    le_congr (Common.mul_one_right _) (pw_add two t (binaryLength (embeddingCap q))).eqSymm
      (mul_le_mul_left (unit t) (unit_positive _))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive b) (unit_positive t)
    (mul_le_mul_left one cost)
    (distance_congr (qmul_congr (read G H).eqSymm (read K L).eqSymm)
      (read _ _).eqSymm (.eqRefl _) (.eqRefl _) (at_label lower G H K L p b hq hr late))

#print axioms matrix_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
