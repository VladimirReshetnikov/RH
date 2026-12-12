import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassOrderDefect

/-! Use the four computed monic products at the conductor.
In the integral basis 1,ω the product of G + Hω and K + Lω
has coefficients GK − 2310HL and GL + HK + HL. -/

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

open TerminalVacuumQuadraticProductRows (constantRows basisRows negativePrime)
open TerminalVacuumCyclotomicAffineRows (affineRows affine_shape observation_affine)
open RationalGaussianEmbedding (embed scalarOne embed_one embed_negative)

def constant (P G H K L : PTm n) := constantRows P (num 2310) G H K L
def linear (P G H K L : PTm n) :=
  affineRows (basisRows P G H K L) (remainder P H L) scalarOne (cyclotomicDegree P)

def value (P p a w G H : PTm n) :=
  specialize w (observation P p a G) (observation P p a H)

theorem shape (G H K L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rowShape (constant q G H K L) (phi q) zero ⋏
      rowShape (linear q G H K L) (phi q) zero :=
  .andI ((TerminalVacuumQuadraticProductRows.product_shape q (num 2310) G H K L hq).andE₁)
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr (.eqRefl _)
      (CyclotomicExactDegree.cyclotomic_degree_phi q hq) (.eqRefl _) (affine_shape _ _ _ _))

theorem add_observation (G H p a : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] observation q p a (affineRows G H scalarOne (cyclotomicDegree q)) ≐
      qadd (observation q p a G) (observation q p a H) := by
  have hm := CyclotomicCompositeValues.phi_degree_positive q hq
  refine (observation_affine G H scalarOne _ q p a hm).eqTrans (qadd_congr (.eqRefl _) ?_)
  have h : Γ ⊢[PRAAx] canonical (observation q p a H) := GaussianRationalFiniteSum.sum_canonical _ _ _
  exact (qmul_congr embed_one (.eqRefl _)).eqTrans ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
    (GaussianReciprocalHorner.qmul_one_right _ h))

theorem product_read (G H K L p a w : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let obs := observation q p a
    let m := remainder q
    Γ ⊢[PRAAx] value q p a w (constant q G H K L) (linear q G H K L) ≐
      combine w (obs (m G K)) (obs (m G L)) (obs (m H K)) (obs (m H L)) := by
  intro obs m
  have hm := CyclotomicCompositeValues.phi_degree_positive q hq
  have c := (observation_affine (m G K) (m H L) (negativePrime (num 2310)) _ q p a hm).eqTrans
    (qadd_congr (.eqRefl _) (qmul_congr
      (embed_negative (GaussianEuclideanDistanceName.fraction (num 2310) one)) (.eqRefl _)))
  have l := (add_observation (basisRows q G H K L) (m H L) p a hq).eqTrans
    (qadd_congr (add_observation (m G L) (m H K) p a hq) (.eqRefl _))
  exact qadd_congr c (qmul_congr (.eqRefl w) l)

#print axioms shape
#print axioms product_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
