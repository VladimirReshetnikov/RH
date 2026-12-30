import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredLattice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictionProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedGain

/-! # Pulling a rational form back to a lattice

For a nonsingular pullback Vᵀ H V, split off the square of the row
lattice determinant of V. The residual form is H on the saturated
columns. Clearing H there suffices even for nonsymmetric H. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalDeterminantValuation (det_val_of_matEq)
open RationalGramPullback (metricGram_pullback metricGram_nonzero_factors metricGram_value)
open RationalLiftCompression (full_of_gram)
open RationalLocalClearing (clearCost restrictionCost det_floor cost_integral_left)
open RationalLocalLattice (rowBasis rowBasisSpan rowBasisSpan_integral rowBasis_span_eq
  rowBasis_det_val width_le rowLatticeVal local_rank)
open RationalLocalOptimalCarry (integralRect_transpose clearCost_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V m k : PTm n}

theorem metric_order (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    let S := rowBasisSpan p V m k
    let G := metricGram H S m k
    Γ ⊢[PRAAx] nonzero (determinant G k) ⋏
      ZT.eq (value p (determinant (metricGram H V m k) k))
        (value p (determinant G k) + ZT.ofNat two * rowLatticeVal p V m k) := by
  intro S G
  have hv := full_of_gram nz
  have wd := width_le hv
  have pull := metricGram_pullback (W := H) (rowBasis_span_eq p V m k hp wd) (matEq_refl G k k)
  have eq := det_val_of_matEq hp (matEq_symm pull) nz
  have good := metricGram_nonzero_factors eq.andE₁
  have rows := rowBasis_det_val p V m k hp wd (local_rank hp hv)
  have g := metricGram_value p G (rowBasis p V m k) k hp good.andE₁ rows.andE₁
  refine .andI good.andE₁ ?_
  ipra_zlc g.andE₂ - eq.andE₂ + 2 * rows.andE₂

theorem metric_floor (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two * rowLatticeVal p V m k)
      (value p (determinant (metricGram H V m k) k) + ZT.ofNat (restrictionCost p H V m m k)) := by
  let S := rowBasisSpan p V m k
  have hs := rowBasisSpan_integral p V m k hp (width_le (full_of_gram nz))
  have cost := cost_integral_left p (transpose S m k) (matMul H S m m k) k m k hp
    (integralRect_transpose _ _ _ _ hs)
  have shift := clearCost_congr_matEq _ _ _ _ _ hp (matMul_assoc (transpose S m k) H S k m m k)
  have bound : Γ ⊢[PRAAx] le (clearCost p (metricGram H S m k) k k) (restrictionCost p H V m m k) :=
    le_congr shift.eqSymm (.eqRefl _) cost
  have order := metric_order hp nz
  have floor := det_floor hp order.andE₁
  ipra_zle zsl floor + sl bound with ZT.toZ_eq order.andE₂

#print axioms metric_order
#print axioms metric_floor

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
