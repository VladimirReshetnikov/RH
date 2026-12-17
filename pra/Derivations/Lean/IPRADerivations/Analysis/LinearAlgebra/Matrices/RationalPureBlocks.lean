import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralSandwich
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPurePermutation

/-! # Permuting equal blocks of a rational direct sum

A permutation preserving the list of forms preserves the direct sum
metric. When it preserves a list of bases, each nonzero transported
block is the identity, even for bases with denominators at the prime.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (range subst_range range_at distinct)
open RationalBlockRank (subst_selector)
open RationalBlockSchur (subst_blk)
open RationalDeterminantFamily (regular subst_regular regular_at transport subst_transport)
open RationalFullRankSolver (blockBases fullColumns left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalIntegralSandwich (transport_congr transport_zero)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F a m N j : PTm n}

/-- The source and target of each tag carry the same block. -/
def along (F a N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift F) (entry (Syn.shift a) (var 0)) ≐ entry (Syn.shift F) (var 0))

ipra_subst along [Syn.shift_subst,Syn.subst_shift,subst_entry]

theorem along_at (h : Γ ⊢[PRAAx] along F a N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry F (entry a j) ≐ entry F j := by
  ipra_elim h at j with [hj] using [along,subst_entry]

theorem permute_isometry (m : PTm n) (ha : Γ ⊢[PRAAx] range a N)
    (hd : Γ ⊢[PRAAx] distinct a N) (h : Γ ⊢[PRAAx] along F a N) :
    Γ ⊢[PRAAx] matEq (metricGram (blockBases F m N) (permute a m N) (N*m) (N*m))
      (blockBases F m N) (N*m) (N*m) := by
  refine block_isometry (V := units m N) hd ?_
  unfold blockIsometries
  ipra_enter [hj] with [ha,h] using [subst_range,subst_along,subst_entry,subst_permute,
    subst_units,subst_matEq,subst_matMul,subst_selector,subst_metricGram]
  ipra_scope j sh Δ shifting [m]
  have col := taggedAction_at (permute_tagged m' ha) hj
  refine .andI col.andE₁ (.andI col.andE₂ ?_)
  ipra_rw [along_at h hj,units_at m' hj] using [subst_matEq,subst_metricGram]
  exact metricGram_id_basis _ _

theorem transport_identity (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] fullColumns F m m) :
    Γ ⊢[PRAAx] integralRect p (transport F (identityMat m) F m) m m := by
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) ?_
    (integralRect_identityMat _ _ hp)
  exact matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _))
    (right_of_equal_width (.eqRefl _) (left_inverse _ _ _ hf))

theorem permute_tests (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] range a N)
    (hg : Γ ⊢[PRAAx] regular F m N) (h : Γ ⊢[PRAAx] along F a N) :
    Γ ⊢[PRAAx] blockTests p F (permute a m N) F m N := by
  unfold blockTests
  ipra_enter [hi,hj] with [hp,ha,hg,h] using [subst_prime,subst_range,subst_regular,subst_along,
    subst_integralRect,subst_transport,subst_entry,subst_blk,subst_permute]
  ipra_scope [i,j] sh Δ shifting [a,m,N]
  ipra_cases eq_or_ne i (entry a' j) as [eq,ne] with [hp,ha,hg,h,hi,hj]
  · ipra_rw [eq,along_at h hj] using [subst_integralRect,subst_transport,subst_entry,subst_blk]
    have main := sparse_block a' (units m' N') m' (range_at _ _ _ ha hj) hj (.eqRefl _)
    ipra_rw [units_at m' hj] at main using [subst_matEq]
    exact transport_congr hp main (transport_identity hp (regular_at hg hj))
  exact transport_zero hp (offColumn_at (sparse_off a' (units m' N') m' hj) hi ne)

theorem permute_gauge (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] range a N)
    (hg : Γ ⊢[PRAAx] regular F m N) (h : Γ ⊢[PRAAx] along F a N) :
    Γ ⊢[PRAAx] integralRect p
      (transport (blockBases F m N) (permute a m N) (blockBases F m N) (N*m)) (N*m) (N*m) :=
  integral_transport hp hg (permute_tests hp ha hg h)

#print axioms permute_isometry
#print axioms permute_gauge

end LeanProofs.IPRA.Analysis.RationalBlockProjection
