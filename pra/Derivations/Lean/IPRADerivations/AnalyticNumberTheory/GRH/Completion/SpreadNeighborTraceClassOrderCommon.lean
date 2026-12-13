import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryLattice

/-! A common observation budget for the embedding Gram and the order product. -/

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

private theorem weaken {x y s : PTm n} (h : Γ ⊢[PRAAx] le (unit t) (unit s))
    (d : Γ ⊢[PRAAx] distanceBounded x y one (unit s)) :
    Γ ⊢[PRAAx] distanceBounded x y one (unit t) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t) (mul_le_mul_left one h) d

theorem weaken_metric {A B d s : PTm n} (h : Γ ⊢[PRAAx] le (unit t) (unit s))
    (r : Γ ⊢[PRAAx] metricClose A B d (unit s)) :
    Γ ⊢[PRAAx] metricClose A B d (unit t) := by
  ipra_enter [hi,hj] with [r,h] using [subst_metricClose,subst_unit,subst_distanceBounded,
    subst_cell,one]
  exact weaken h (metric_read r hi hj)

theorem common_rows (G H K L p t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (clock q G H K L (binaryClock q (succ t))) p) :
    Γ ⊢[PRAAx] compatible (fieldFrame p q (succ (bits q H L t))) q (unit t) G H K L := by
  have e : Γ ⊢[PRAAx] bits q H L (succ t) ≐ succ (bits q H L t) := succ_add _ _
  unfold compatible
  ipra_enter [hi] with [hq,late,e] using [subst_fieldFrame,subst_clock,subst_bits,
    subst_binaryClock,subst_unit,phi]
  ipra_scope i sh Δ
  have h : Δ ⊢[PRAAx] le (unit (sh t)) (unit (succ (sh t))) :=
    le_congr (Common.mul_one_right _) (pw_succ two (sh t)).eqSymm
      (mul_le_mul_left _ (le_succ_self one))
  have test₀ : Δ ⊢[PRAAx] test (fieldFrame (sh p) (sh q) (bits (sh q) (sh H) (sh L) (succ (sh t))))
      (sh q) (unit (sh t)) (sh G) (sh H) (sh K) (sh L) i :=
    weaken h (any_row (sh G) (sh H) (sh K) (sh L) (sh p) (succ (sh t)) hq hi late)
  ipra_rw [e] at test₀ using [subst_test,subst_fieldFrame]
  exact test₀

#print axioms common_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
