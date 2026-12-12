import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryColumns

/-! Compare the four entries of the actual two-embedding Gram.
The two mixed products cancel their imaginary parts exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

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

theorem quadratic_00 (H R : PTm n) :
    Γ ⊢[PRAAx] cell (gram (twoRows (omega H R)) two two) zero zero ≐ cell block zero zero := by
  refine Prf.eqTrans ?_ block00.eqSymm
  refine two_row_gram (by ipra_le!) (by ipra_le!)
    (first_col _ (by ipra_le!)) (first_col _ (by ipra_le!))
    (first_col _ (by ipra_le!)) (first_col _ (by ipra_le!))
    ?_
  unfold naturalPoint
  ipra_gauss_eq

theorem quadratic_01 (R : PTm n) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] cell (gram (twoRows (omega H R)) two two) zero one ≐ cell block zero one := by
  refine Prf.eqTrans ?_ block01.eqSymm
  refine two_row_gram (by ipra_le!) (by ipra_le!)
    (first_col _ (by ipra_le!)) (first_col _ (by ipra_le!)) (second_upper _) (second_lower _) ?_
  unfold omega naturalPoint
  ipra_gauss_eq

theorem quadratic_10 (R : PTm n) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] cell (gram (twoRows (omega H R)) two two) one zero ≐ cell block one zero := by
  refine Prf.eqTrans ?_ block10.eqSymm
  refine two_row_gram (by ipra_le!) (by ipra_le!) (second_upper _) (second_lower _)
    (first_col _ (by ipra_le!)) (first_col _ (by ipra_le!)) ?_
  unfold omega naturalPoint
  ipra_gauss_eq

theorem quadratic_11 (R : PTm n) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] cell (gram (twoRows (omega H R)) two two) one one ≐ quadraticValue H R := by
  refine two_row_gram (by ipra_le!) (by ipra_le!) (second_upper _) (second_lower _)
    (second_upper _) (second_lower _) ?_
  unfold omega quadraticValue fraction
  ipra_gauss_eq

theorem quadratic_metric (t : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] distanceBounded (cell (gram (quadraticFrame t) two two) i j)
      (cell block i j) one (unit t) := by
  unfold quadraticFrame
  ipra_rcases lt_two_cases hi as iz | io with [hj]
  · ipra_rw [iz] using [subst_distanceBounded,subst_cell]
    ipra_rcases lt_two_cases hj as jz | jo
    · ipra_rw [jz,quadratic_00] using [subst_distanceBounded,subst_cell]
      exact MetricTactics.distance_refl (unit_positive t)
    · ipra_rw [jo,quadratic_01 _ (mesh_positive t)] using [subst_distanceBounded,subst_cell]
      exact MetricTactics.distance_refl (unit_positive t)
  · ipra_rw [io] using [subst_distanceBounded,subst_cell]
    ipra_rcases lt_two_cases hj as jz | jo
    · ipra_rw [jz,quadratic_10 _ (mesh_positive t)] using [subst_distanceBounded,subst_cell]
      exact MetricTactics.distance_refl (unit_positive t)
    · ipra_rw [jo,quadratic_11 _ (mesh_positive t),block11] using [subst_distanceBounded,subst_cell]
      exact quadratic_distance t

#print axioms quadratic_metric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
