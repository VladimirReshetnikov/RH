import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryLattice

/-! The finite rows of the quadratic factor have trace exactly
one. Each observation satisfies the order relation w − w² = 2310
up to the requested error. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution weight productLaw)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts signed_mul subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (qmul qadd qzero ofGaussian subst_ofGaussian)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open ComplexLogarithmRemainder (code subst_code)
open SpreadOrthogonalProjector (adjoint gram subst_gram)
open SpreadNeighborOrdinaryBlock (block blockValue block_at block00 block01 block10 block11 lt_two_cases subst_block)
open RationalSquareRootBounds (root subst_root)
variable {H R i j t : PTm n}

open GaussianRationalMetric (qsub)

def upperRoot (t : PTm n) := omega (binaryMesh t) (binaryRoot (binaryMesh t))
ipra_subst upperRoot [subst_omega,subst_binaryMesh,subst_binaryRoot]

theorem root_trace {H : PTm n} (R : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] qadd (omega H R) (point (omega H R)) ≐ naturalPoint one := by
  unfold omega naturalPoint
  ipra_gauss_eq

open GaussianRationalRoundedPower (distance_mul_left_one)
private def halfUnit : PTm n := ofGaussian ComplexLogarithmRemainder.oneCode two

private theorem half_bounded : Γ ⊢[PRAAx] bounded (halfUnit : PTm n) one one := by
  unfold halfUnit
  ipra_gauss_bound

private theorem order_bound (t : PTm n) :
    let H := binaryMesh t
    let R := binaryRoot H
    Γ ⊢[PRAAx] distanceBounded (qmul halfUnit (quadraticValue H R)) (naturalPoint (num 2310)) one (unit t) := by
  have exactHalf : Γ ⊢[PRAAx] qmul halfUnit (naturalPoint (num 4620)) ≐ naturalPoint (num 2310) := by
    unfold halfUnit naturalPoint
    ipra_gauss_eq
  exact distance_congr (.eqRefl _) exactHalf (one_mul _) (.eqRefl _)
    (distance_mul_left_one (unit_positive t) half_bounded (quadratic_distance t))

private theorem upper_value (R : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] qsub (omega H R) (qmul (omega H R) (omega H R)) ≐
      qmul halfUnit (quadraticValue H R) := by
  unfold omega halfUnit quadraticValue fraction
  ipra_gauss_eq

private theorem lower_value (R : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] qsub (point (omega H R)) (qmul (point (omega H R)) (point (omega H R))) ≐
      qmul halfUnit (quadraticValue H R) := by
  unfold omega halfUnit quadraticValue fraction
  ipra_gauss_eq

theorem order_samples (t : PTm n) :
    let u := upperRoot t
    let v := point u
    Γ ⊢[PRAAx] (qadd u v ≐ naturalPoint one) ⋏
      distanceBounded (qsub u (qmul u u)) (naturalPoint (num 2310)) one (unit t) ⋏
      distanceBounded (qsub v (qmul v v)) (naturalPoint (num 2310)) one (unit t) := by
  have h := mesh_positive (Γ := Γ) t
  have b := order_bound (Γ := Γ) t
  let R := binaryRoot (binaryMesh t)
  exact .andI (root_trace R h) (.andI
    (distance_congr (upper_value R h).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) b)
    (distance_congr (lower_value R h).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) b))

#print axioms order_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
