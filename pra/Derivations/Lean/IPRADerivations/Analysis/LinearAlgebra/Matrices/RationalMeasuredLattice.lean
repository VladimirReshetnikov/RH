import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReaderGramFloor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest

/-! # Exact prime order of a rectangular Gram determinant

Split the matrix of independent columns into its integral Smith
span and a square basis of the row lattice. The determinant of the
Gram matrix retains twice the signed lattice order and the order
of the integral span Gram matrix. The latter can be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 16600

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalDeterminantPrimeFloor (integral_nonnegative product_nonnegative)
open RationalDeterminantValuation (det_val_of_matEq)
open RationalFullRankSolver (fullColumns)
open RationalGramPullback (metricGram_pullback metricGram_nonzero_factors metricGram_value)
open RationalLocalClearing (gram_nonzero clearCost colClearMat_clears colClearMat_det_val)
open RationalLocalLattice (rowBasisCoord rowBasisSpan rowBasis rowLatticeVal hasFullColRank
  rowBasisCoord_integral rowBasisSpan_integral rowBasis_span_eq rowBasis_det_val
  fullColRank_of_witness width_le row_basis_integral)
open RationalLocalOptimalCarry (integralRect_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X L r : PTm n}

def gram (X L r : PTm n) := matMul (transpose X L r) X r L r

def residual (p X L r : PTm n) :=
  value p (determinant (gram (rowBasisSpan p X L r) L r) r)

theorem residual_nonnegative (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (residual p X L r) := by
  have hs := rowBasisSpan_integral p X L r hp (width_le rank)
  exact integral_nonnegative p _ _ hp (integralMatrix_of_integralRect
    (integralRect_matMul _ _ _ _ _ _ hp (integralRect_transpose _ _ _ _ hs) hs))

theorem gram_order (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r) :
    Γ ⊢[PRAAx] hasFullColRank p X L r ⋏
      ZT.eq (value p (determinant (gram X L r) r))
        (ZT.ofNat two * rowLatticeVal p X L r + residual p X L r) := by
  let S := rowBasisSpan p X L r
  let R := rowBasis p X L r
  have bare (V : PTm n) : Γ ⊢[PRAAx] matEq (metricGram (identityMat L) V L r) (gram V L r) r r :=
    matMul_congr_left V r L r (matMul_id_right _ _ _)
  have dim := width_le rank
  have pull := metricGram_pullback (rowBasis_span_eq p X L r hp dim) (bare S)
  have eq := det_val_of_matEq hp (matEq_trans (matEq_symm pull) (bare X)) (gram_nonzero rank)
  have nz := metricGram_nonzero_factors eq.andE₁
  have full := fullColRank_of_witness p X (rowBasisCoord p X L r) L r hp dim
    (rowBasisCoord_integral p X L r hp dim) nz.andE₂
  have rows := rowBasis_det_val p X L r hp dim full
  have g := metricGram_value p (gram S L r) R r hp nz.andE₁ nz.andE₂
  refine .andI full ?_
  unfold residual
  ipra_lc ZT.toZ_eq g.andE₂ - ZT.toZ_eq eq.andE₂ + 2 * ZT.toZ_eq rows.andE₂

theorem lattice_floor (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two * rowLatticeVal p X L r)
      (value p (determinant (gram X L r) r)) := by
  have eq := (gram_order hp rank).andE₂
  have h := residual_nonnegative hp rank
  ipra_zle zsl h with ZT.toZ_eq eq

/-- Clearing denominators discards the positive Smith orders. -/
theorem lattice_vs_clearing (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (clearCost p X L r))) (rowLatticeVal p X L r) := by
  have rows := rowBasis_det_val p X L r hp (width_le rank) (gram_order hp rank).andE₁
  have d := colClearMat_det_val p X L r hp
  have h := product_nonnegative p _ _ r hp rows.andE₁ d.andE₁
    (integralMatrix_of_integralRect (row_basis_integral hp rank (colClearMat_clears p X L r hp)))
  ipra_zle zsl h with -ZT.toZ_eq rows.andE₂ - ZT.toZ_eq d.andE₂

#print axioms residual_nonnegative
#print axioms gram_order
#print axioms lattice_floor
#print axioms lattice_vs_clearing

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
