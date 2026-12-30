import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScanMultiplier

/-! # Paying every sampled order with a computed multiplier

For a fixed nonsingular matrix prescribe the required order plus
the signed cost of scanning its entries at each prime up to the
comparison limit of its determinant. Beyond that limit the target
is nonpositive and the determinant has no denominator to clear. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 52600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalDiagonalMatrix (scanMultiplier scan_nonzero scan_below scan_above)
open RationalPrimeValuation (nonzero one_value prescribed_outside)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e M : PTm 1) {p : PTm 1}

theorem requiredOrder_nonpositive (N : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (far : Γ ⊢[PRAAx] le (principalData q q.tailOrder one).far N) (late : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] zle (requiredOrder q r v e M p) (ZT.ofNat zero) := by
  have h := localSplit_of_sample q r v e M hp (sample_product_above q r v e M N hp far late)
  have z := prescribed_outside (sampleOrders q r v e M) (var 0) N hp late
  unfold localSplit sampleProduct at h
  ipra_zle zsl h with -ZT.toZ_eq z - ZT.toZ_eq (one_value p hp).andE₂

variable (A m : PTm 1)

def entryMultiplier :=
  scanMultiplier (sampleOrders q r v e M) A m (comparisonLimit q (determinant A m))

theorem entryMultiplier_nonzero : Γ ⊢[PRAAx] nonzero (entryMultiplier q r v e M A m) :=
  scan_nonzero _ _ _ _

theorem entryMultiplier_split (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] localSplit q r v e M p (determinant A m) (entryMultiplier q r v e M A m) := by
  let N := comparisonLimit q (determinant A m)
  refine .orE (lt_or_le p N) ?_ ?_
  · exact scan_below (sampleOrders q r v e M) A m N hp.wk Prf.hyp0 ha.wk
  · have far : Γ ⊢[PRAAx] le (principalData q q.tailOrder one).far N :=
      le_trans (le_add_right _ _) (le_succ_self _)
    exact scan_above (sampleOrders q r v e M) A m N hp.wk Prf.hyp0
      (Common.succ_le_succ (le_add_left _ _))
      (requiredOrder_nonpositive q r v e M N hp.wk far.wk Prf.hyp0)

#print axioms requiredOrder_nonpositive
#print axioms entryMultiplier_nonzero
#print axioms entryMultiplier_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
