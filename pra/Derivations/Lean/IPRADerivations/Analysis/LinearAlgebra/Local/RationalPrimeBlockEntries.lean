import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeBlockTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeEntries

/-! # Prime ideal membership of every entry of a matrix over an order -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_at subst_isBlockAlgMat)
open RationalBlockSchur (blk subst_blk)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalIntegralRepresentation (orderData subst_orderData subst_residuePlace)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D A X U V i j : PTm n}

def primeEntries (p E a h A X U V : PTm n) :=
  let s := fun t : PTm n => Syn.shift (Syn.shift t)
  Fm.all (lt (var 0) (Syn.shift U) ⟶ Fm.all (lt (var 0) (s V) ⟶
    primeEntry (s p) (s E) (s a) (s h) (s A) (blk (s X) (var 1) (var 0) (s h))))

ipra_subst primeEntries [subst_primeEntry,subst_blk,subst_up_shift]

theorem primeEntries_at (f : Γ ⊢[PRAAx] primeEntries p E a h A X U V)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] primeEntry p E a h A (blk X i j h) := by
  ipra_elim f at i with [hi] using [primeEntries,subst_primeEntry,subst_blk,subst_up_shift]
    at j with [hj] using [subst_primeEntry,subst_blk]

theorem prime_entries (hp : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] orderData E a h D)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (ia : Γ ⊢[PRAAx] integerRect A h h)
    (rx : Γ ⊢[PRAAx] isBlockAlgMat E a U V h X) (ix : Γ ⊢[PRAAx] integralRect p X (U*h) (V*h)) :
    Γ ⊢[PRAAx] Fm.iff (blockPrimes p E h A X U V) (primeEntries p E a h A X U V) := by
  refine .iffI ?_ ?_
  · ipra_enter [t] with [hp,ord,ra,ia,rx,ix]
    unfold primeEntries
    ipra_enter [hi,hj] with [hp,ord,ra,ia,rx,ix,t] using [subst_prime,subst_orderData,
      subst_inRegAlg,subst_integerRect,subst_isBlockAlgMat,subst_integralRect,subst_blockPrimes,
      subst_primeEntry,subst_blk]
    have e := prime_entry hp ord ra ia (isBlockAlgMat_at rx hi hj) (integralRect_blk ix hi hj)
    exact e.iffMp (blockPrimes_at hp t hi hj)
  · ipra_enter [t] with [hp,ord,ra,ia,rx,ix]
    unfold blockPrimes
    ipra_enter [w,sel] with [hp,ord,ra,ia,rx,ix,t] using [subst_prime,subst_orderData,
      subst_inRegAlg,subst_integerRect,subst_isBlockAlgMat,subst_integralRect,subst_primeEntries,
      subst_residuePlace,subst_vanishes,subst_bound,subst_matMul,subst_blockMetric,subst_regRep]
    refine recover_block_bound hp ord.andE₂.andE₂.andE₂.andE₂ ?_
    unfold blockBounds
    ipra_enter [hi,hj] with [hp,ord,ra,ia,rx,ix,t,w,sel] using [subst_prime,subst_orderData,
      subst_inRegAlg,subst_integerRect,subst_isBlockAlgMat,subst_integralRect,subst_primeEntries,
      subst_residuePlace,subst_vanishes,subst_bound,subst_matMul,subst_blockMetric,subst_regRep,
      subst_blk,LeanProofs.IPRA.InductTactics.ztShift_subst_up]
    simp only [LeanProofs.IPRA.InductTactics.ztShift,ZT.subst,ZT.ofNat,one,PTm.subst_succ,PTm.subst_zero]
    have e := prime_entry hp ord ra ia (isBlockAlgMat_at rx hi hj) (integralRect_blk ix hi hj)
    exact of_equal hp (blk_mul_blockMetric_left _ _ _ _ _ _ _ hi hj)
      (atPrimes_apply (e.iffMpr (primeEntries_at t hi hj)) w sel)

#print axioms subst_primeEntries
#print axioms primeEntries_at
#print axioms prime_entries

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
