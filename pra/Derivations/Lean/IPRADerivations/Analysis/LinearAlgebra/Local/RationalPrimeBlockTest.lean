import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeLocalTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRepeatedBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormDivisibility

/-! # Simultaneous tests at prime ideals on rectangular matrices

Test all entries at each prime kernel containing the generator A.
Each entry is represented by a square block of the rational matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_at subst_isBlockAlgMat)
open RationalBlockSchur (blk subst_blk)
open RationalIntegralRepresentation (orderData subst_orderData residuePlace subst_residuePlace)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D A B X U V T i j : PTm n}

def blockPrimes (p E h A X U V : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.all (residuePlace (s E) (s h) (s p) (var 0) ⟶
    vanishes (s p) (s E) (s h) (var 0) (s A) (s h) ⟶
    bound (s p) (matMul (blockMetric (regRep (s E) (s h) (var 0)) (s U) (s h))
      (s X) (s U*s h) (s U*s h) (s V*s h)) (s U*s h) (s V*s h) (ZT.ofNat one))

ipra_subst blockPrimes [subst_residuePlace,subst_vanishes,subst_bound,subst_matMul,
  subst_blockMetric,subst_regRep]

theorem blockPrimes_apply (test : Γ ⊢[PRAAx] blockPrimes p E h A X U V)
    (w : Γ ⊢[PRAAx] residuePlace E h p T) (sel : Γ ⊢[PRAAx] vanishes p E h T A h) :
    Γ ⊢[PRAAx] bound p (matMul (blockMetric (regRep E h T) U h) X (U*h) (U*h) (V*h))
      (U*h) (V*h) (ZT.ofNat one) := by
  ipra_elim test at T with [w,sel] using [blockPrimes,subst_residuePlace,subst_vanishes,
    subst_bound,subst_matMul,subst_blockMetric,subst_regRep]

theorem blockPrimes_at (hp : Γ ⊢[PRAAx] prime p)
    (test : Γ ⊢[PRAAx] blockPrimes p E h A X U V)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] atPrimes p E h A (blk X i j h) h := by
  unfold atPrimes
  ipra_enter [w,sel] with [hp,test,hi,hj] using
    [subst_prime,subst_blockPrimes,subst_residuePlace,subst_vanishes,subst_blk]
  exact of_equal hp (matEq_symm (blk_mul_blockMetric_left _ _ _ _ _ _ _ hi hj))
    (block_bound hp (blockPrimes_apply test w sel) hi hj)

theorem blockPrimes_of_divides (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (div : Γ ⊢[PRAAx] leftDivides p (blockMetric A U h) X (U*h) (V*h)) :
    Γ ⊢[PRAAx] blockPrimes p E h A X U V := by
  unfold blockPrimes
  ipra_enter [w,sel] with [hp,hh,div] using [subst_prime,subst_residuePlace,subst_vanishes,
    subst_bound,subst_matMul,subst_blockMetric,subst_regRep,subst_leftDivides]
  exact bound_of_leftDivides hp (repeated_bound _ hp hh sel) div

theorem prime_block_test (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (red : Γ ⊢[PRAAx] reducedAt p E h)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (ia : Γ ⊢[PRAAx] integralRect p A h h) (ib : Γ ⊢[PRAAx] integralRect p B h h)
    (ab : Γ ⊢[PRAAx] bound p (matMul A B h h h) h h (ZT.ofNat one))
    (rx : Γ ⊢[PRAAx] isBlockAlgMat E a U V h X)
    (ix : Γ ⊢[PRAAx] integralRect p X (U*h) (V*h))
    (test : Γ ⊢[PRAAx] blockPrimes p E h A X U V) :
    Γ ⊢[PRAAx] bound p (matMul (blockMetric B U h) X (U*h) (U*h) (V*h))
      (U*h) (V*h) (ZT.ofNat one) := by
  refine recover_block_bound hp ord.andE₂.andE₂.andE₂.andE₂ ?_
  unfold blockBounds
  ipra_enter [hi,hj] with [hp,ord,red,ra,rb,ia,ib,ab,rx,ix,test] using [subst_prime,
    subst_orderData,subst_reducedAt,subst_inRegAlg,subst_integralRect,subst_bound,
    subst_matMul,subst_blockMetric,subst_blk,subst_isBlockAlgMat,subst_blockPrimes,
    LeanProofs.IPRA.InductTactics.ztShift_subst_up]
  simp only [LeanProofs.IPRA.InductTactics.ztShift,ZT.subst,ZT.ofNat,one,PTm.subst_succ,PTm.subst_zero]
  exact of_equal hp (blk_mul_blockMetric_left _ _ _ _ _ _ _ hi hj)
    (prime_local_test hp ord red ra rb ia ib ab (isBlockAlgMat_at rx hi hj)
      (integralRect_blk ix hi hj) (blockPrimes_at hp test hi hj))

#print axioms subst_blockPrimes
#print axioms blockPrimes_apply
#print axioms blockPrimes_at
#print axioms blockPrimes_of_divides
#print axioms prime_block_test

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
