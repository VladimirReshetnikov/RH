import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGramVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowColumnFloor

/-! # Prime estimates for Gram determinants by scanning a local matrix

Use successive row and column minima in a local metric. Its
determinant contributes only the difference between the two
metric volumes. Optional changes of coordinates before the scans
can uncover additional divisibility by cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 975000
set_option maxRecDepth 22800

namespace LeanProofs.IPRA.Analysis.RationalGramVolume

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalDeterminantPrimeFloor (product_value)
open RationalDiagonalMatrix (rowColumnCost row_column_floor)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H A K B Y m : PTm n} {target allowance : ZT n}

theorem scan_bound
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero (determinant (product H A m) m))
    (hk : Γ ⊢[PRAAx] nonzero (determinant K m))
    (hy : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (same : Γ ⊢[PRAAx] rationalEq (determinant B m) (determinant A m))
    (cost : Γ ⊢[PRAAx] zle (target + value p (determinant K m) +
      rowColumnCost p (gramMatrix (product K B m) Y m) m)
      (value p (determinant H m) + allowance)) :
    Γ ⊢[PRAAx] zle target (value p (determinant (gramMatrix (product H A m) Y m) m) +
      allowance) := by
  have shift := change_metric hp ha hk hy same
  have bound := row_column_floor p _ m hp shift.andE₁
  ipra_zle zsl bound + zsl cost with ZT.toZ_eq shift.andE₂

def changedCost (p U G V m : PTm n) : ZT n :=
  value p (determinant U m) + value p (determinant V m) +
    rowColumnCost p (product (product U G m) V m) m

theorem changed_floor {U G V : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] nonzero (determinant U m))
    (hg : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hv : Γ ⊢[PRAAx] nonzero (determinant V m)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (changedCost p U G V m + value p (determinant G m)) := by
  have left := product_value p U G m hp hu hg
  have both := product_value p _ V m hp left.andE₁ hv
  have bound := row_column_floor p _ m hp both.andE₁
  unfold changedCost
  ipra_zle zsl bound with -ZT.toZ_eq both.andE₂ - ZT.toZ_eq left.andE₂

theorem changed_bound {U V : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero (determinant (product H A m) m))
    (hk : Γ ⊢[PRAAx] nonzero (determinant K m))
    (hy : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (same : Γ ⊢[PRAAx] rationalEq (determinant B m) (determinant A m))
    (hu : Γ ⊢[PRAAx] nonzero (determinant U m))
    (hv : Γ ⊢[PRAAx] nonzero (determinant V m))
    (cost : Γ ⊢[PRAAx] zle (target + value p (determinant K m) +
      changedCost p U (gramMatrix (product K B m) Y m) V m)
      (value p (determinant H m) + allowance)) :
    Γ ⊢[PRAAx] zle target (value p (determinant (gramMatrix (product H A m) Y m) m) +
      allowance) := by
  have shift := change_metric hp ha hk hy same
  have bound := changed_floor hp hu shift.andE₁ hv
  ipra_zle zsl bound + zsl cost with ZT.toZ_eq shift.andE₂

#print axioms scan_bound
#print axioms changed_floor
#print axioms changed_bound

end LeanProofs.IPRA.Analysis.RationalGramVolume
