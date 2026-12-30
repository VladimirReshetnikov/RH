import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowColumnFloor
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorExponent

/-! # A multiplier prescribed by signed row and column costs

Given an order target at each prime, prescribe a rational multiplier
using the entry scans below a cutoff. The determinant times this
multiplier meets the targets if they are nonpositive beyond the cutoff
and the cutoff exceeds the denominator of the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.Analysis.RationalDiagonalMatrix

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (subst_transpose)
open RationalDiagonalDeterminant (subst_diagonalValuation)
open RationalMatrixProductDeterminant (subst_product)
open RationalPrimeValuation (nonzero value value_nonnegative_of_lt prescribed
  prescribed_at prescribed_nonzero prescribed_outside)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ}

ipra_subst rowCost [subst_diagonalValuation,subst_rowScales]
ipra_subst rowColumnCost [ZT.subst_add,subst_rowCost,subst_transpose,subst_product,
  subst_diagonal,subst_rowScales]

variable {Γ : List (Fm PTm 1)} (f : ZT 2) (A m N : PTm 1) {p : PTm 1}

def scanOrders := f + rowColumnCost (var 0) (Syn.shift A) (Syn.shift m)

def scanMultiplier := prescribed (scanOrders f A m) (var 0) N

theorem scan_nonzero : Γ ⊢[PRAAx] nonzero (scanMultiplier f A m N) :=
  prescribed_nonzero _ _ _

theorem scan_at (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] ZT.eq (value p (scanMultiplier f A m N))
      (f.subst ![p,var 0] + rowColumnCost p A m) := by
  simpa only [scanMultiplier,scanOrders,ZT.subst_add,subst_rowColumnCost,subst_shift_unary,
    Syn.subst_var,Matrix.cons_val_zero] using prescribed_at (scanOrders f A m) (var 0) N hp hi

theorem scan_below (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N)
    (ha : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] zle (f.subst ![p,var 0])
      (value p (determinant A m) + value p (scanMultiplier f A m N)) := by
  have eq := scan_at f A m N hp hi
  have bound := row_column_floor p A m hp ha
  ipra_zle zsl bound with ZT.toZ_eq eq

theorem scan_above (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le N p)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (determinant A m)) N)
    (off : Γ ⊢[PRAAx] zle (f.subst ![p,var 0]) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (f.subst ![p,var 0])
      (value p (determinant A m) + value p (scanMultiplier f A m N)) := by
  have h := value_nonnegative_of_lt hp (lt_of_lt_of_le cover hi)
  have eq := prescribed_outside (scanOrders f A m) (var 0) N hp hi
  unfold scanMultiplier
  ipra_zle zsl h + zsl off with ZT.toZ_eq eq

#print axioms scan_nonzero
#print axioms scan_at
#print axioms scan_below
#print axioms scan_above

end LeanProofs.IPRA.Analysis.RationalDiagonalMatrix
