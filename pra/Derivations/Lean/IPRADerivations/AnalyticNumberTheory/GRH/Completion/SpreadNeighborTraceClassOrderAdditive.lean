import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderAddition

/-! An internal all-row equality for addition in the same embedding chart used by
the lattice Gram and the multiplicative estimate. -/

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

open GaussianRationalHorner (subst_qadd)
open GaussianRationalRowElimination (row_dot_congr)

def addAt (A q G H K L i : PTm n) : Fm PTm n :=
  readAt A q i (plus q G K) (plus q H L) ≐ qadd (readAt A q i G H) (readAt A q i K L)

def additive (A q G H K L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift q)*two) ⟶ addAt (Syn.shift A) (Syn.shift q)
    (Syn.shift G) (Syn.shift H) (Syn.shift K) (Syn.shift L) (var 0))

ipra_subst addAt [subst_qadd,subst_readAt,subst_plus]
ipra_subst additive [Syn.subst_shift,Syn.shift_subst,subst_addAt,phi]

theorem plus_at (G H K L p t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt a (phi q*two)) :
    Γ ⊢[PRAAx] addAt (fieldFrame p q t) q G H K L a := by
  ipra_rcases lt_or_le a (phi q) as h | h with [hq,hi]
  · exact plus_project false G H K L p t hq h
  · have e := eq_add_of_le h
    have f := lt_congr e (.eqRefl _) hi
    have hr : le (phi q) a :: Γ ⊢[PRAAx] lt (monus a (phi q)) (phi q) := by ipra_le sl f
    have d := fun X => row_dot_congr (.eqRefl (fieldFrame p q t)) (.eqRefl (phi q*two)) (.eqRefl X) e
    exact (d _).eqTrans ((plus_project true G H K L p t hq hr).eqTrans
      (qadd_congr (d _).eqSymm (d _).eqSymm))

theorem add_rows (G H K L p t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] additive (fieldFrame p q t) q G H K L := by
  unfold additive
  ipra_enter [hi] with [hq] using [subst_fieldFrame,phi]
  ipra_scope i sh Δ
  exact plus_at (sh G) (sh H) (sh K) (sh L) (sh p) (sh t) hq hi

#print axioms add_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
