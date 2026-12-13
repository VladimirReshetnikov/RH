import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderAdditive

/-! The ordinary conductor, the full place count, both selected integral blocks,
and a single cofinal embedding table. All numerical row, precision and product
claims refer to this same table. This result concerns the presented order,
without an identification of the maximal ring of integers. -/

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

open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open SpreadNeighborCyclotomic (conductor_positive powerBasis form field_metric)
open SpreadNeighborKronecker (kron)
open CyclotomicRowsIntegerCompanion (integerRows)

theorem witness (x G H K L t floor : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G (fullCount q x) zero)
    (h : Γ ⊢[PRAAx] integerRows H (fullCount q x) zero)
    (k : Γ ⊢[PRAAx] integerRows K (fullCount q x) zero)
    (l : Γ ⊢[PRAAx] integerRows L (fullCount q x) zero) :
    let c := conductor q x
    let f := fullCount q x
    let p := phase c G H K L t + floor
    let A := matrix c H L t p
    let T := kron SpreadNeighborOrdinaryBlock.block (form (powerBasis c)) two f two f
    Γ ⊢[PRAAx] le floor p ⋏ (block c (plus c G K) ⋏ block c (plus c H L)) ⋏
      (block c (constant c G H K L) ⋏ block c (linear c G H K L)) ⋏
      additive A c G H K L ⋏ compatible A c (unit t) G H K L ⋏
      metricClose (gram A (f*two) (f*two)) T (f*two) (unit t) := by
  intro c f p A T
  let s := bits c H L t
  have hc := conductor_positive x hq
  have late : Γ ⊢[PRAAx] le (phase c G H K L t) p := le_add_right _ _
  have hp : Γ ⊢[PRAAx] le (tensorClock c (succ s)) p := le_trans (le_add_right _ _) late
  have hr : Γ ⊢[PRAAx] le (clock c G H K L (binaryClock c (succ t))) p :=
    le_trans (le_add_left _ _) late
  exact .andI (le_add_left _ _)
    (.andI (.andI (plus_integral G K hc g k) (plus_integral H L hc h l))
      (.andI (closed G H K L hc g h k l) (.andI (add_rows G H K L p (succ s) hc)
        (.andI (common_rows G H K L p t hc hr)
          (weaken_metric (bits_paid c H L t) (field_metric s hc hp))))))

#print axioms witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
