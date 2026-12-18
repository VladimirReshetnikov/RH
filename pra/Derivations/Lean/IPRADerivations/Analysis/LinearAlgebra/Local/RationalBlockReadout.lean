import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRectangularBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest

/-! # Recover rectangular measurements from square local frames

Form a direct sum of the integral changes of generators. The same
rectangular measurements can then be used at all primes, even though
the square test frames are chosen separately at each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalImageIntersection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open RationalActionScale (integral_readout)
open RationalBlockMatrices (integralRect_hcatMat integralRect_vcatMat)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular (integralRect_zeroMat)
open RationalFullRankSolver (blockBases subst_blockBases blockBases_succ)
open RationalLocalLattice (rowBasis rowBasisSpan subst_rowBasis subst_rowBasisSpan
  rowBasis_span_eq rowBasisSpan_integral)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (matEq_zero_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B F b c m k N i : PTm n}

theorem directSum_integral (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralRect p A b m)
    (hb : Γ ⊢[PRAAx] integralRect p B c k) :
    Γ ⊢[PRAAx] integralRect p (directSum A B b c m k) (b+c) (m+k) :=
  integralRect_vcatMat _ _ _ _ _ _
    (integralRect_hcatMat _ _ _ _ _ _ ha (integralRect_zeroMat _ _ _ hp))
    (integralRect_hcatMat _ _ _ _ _ _ (integralRect_zeroMat _ _ _ hp) hb)

private def spanBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  rowBasisSpan (fstT x) (entry (sndT x) (var 0)) (fstT y) (sndT y)

def spanList (p A b m N : PTm n) :=
  sequence spanBody N (pairT (pairT p A) (pairT b m))

def blockFrames (p A F b m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift F) (var 0) ≐
    rowBasis (Syn.shift p) (entry (Syn.shift A) (var 0)) (Syn.shift b) (Syn.shift m))

ipra_subst spanList
ipra_subst blockFrames [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_rowBasis]

theorem spanList_at (p A b m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (spanList p A b m N) i ≐ rowBasisSpan p (entry A i) b m := by
  refine (sequence_decode spanBody hi).eqTrans ?_
  ipra_eval [spanBody,subst_rowBasisSpan,subst_entry]

theorem blockFrames_at (h : Γ ⊢[PRAAx] blockFrames p A F b m N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry F i ≐ rowBasis p (entry A i) b m := by
  ipra_elim h at i with [hi] using [blockFrames,subst_entry,subst_rowBasis]

theorem span_integral (A N : PTm n) (hp : Γ ⊢[PRAAx] prime p) (width : Γ ⊢[PRAAx] le m b) :
    Γ ⊢[PRAAx] integralRect p (rectBlocks (spanList p A b m N) b m N) (N*b) (N*m) := by
  generalize e : spanList p A b m N = L
  have rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integralRect (Syn.shift p) (entry (Syn.shift L) (var 0)) (Syn.shift b) (Syn.shift m)) := by
    rw [← e]
    ipra_enter [hi] with [hp,width] using [subst_prime,subst_spanList]
    ipra_rw [spanList_at _ _ _ _ hi] using [subst_integralRect]
    exact rowBasisSpan_integral _ _ _ _ hp width
  ipra_binduct_upto N using [subst_integralRect,subst_rectBlocks]
  · ipra_rw [rectBlocks_zero,zero_mul,zero_mul] using [subst_integralRect]
    exact integralRect_zeroMat _ _ _ hp
  · ipra_step [ih,hi] with [hp] using [subst_prime,subst_integralRect,subst_rectBlocks]
    ipra_rw [rectBlocks_succ,succ_mul,succ_mul] using [subst_integralRect]
    exact directSum_integral hp ih (rows.allOpen.wk.wk.impE hi)

theorem span_product (hp : Γ ⊢[PRAAx] prime p) (width : Γ ⊢[PRAAx] le m b)
    (h : Γ ⊢[PRAAx] blockFrames p A F b m N) :
    let R := rectBlocks (spanList p A b m N) b m N
    Γ ⊢[PRAAx] matEq (matMul R (blockBases F m N) (N*b) (N*m) (N*m))
      (rectBlocks A b m N) (N*b) (N*m) := by
  dsimp only
  generalize e : spanList p A b m N = L
  have rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (entry (Syn.shift L) (var 0)) (entry (Syn.shift F) (var 0))
        (Syn.shift b) (Syn.shift m) (Syn.shift m)) (entry (Syn.shift A) (var 0))
        (Syn.shift b) (Syn.shift m)) := by
    rw [← e]
    ipra_enter [hi] with [hp,width,h] using [subst_prime,subst_spanList,subst_blockFrames]
    ipra_rw [spanList_at _ _ _ _ hi,blockFrames_at h hi] using [subst_matEq,subst_matMul]
    exact matEq_symm (rowBasis_span_eq _ _ _ _ hp width)
  ipra_binduct_upto N using [subst_matEq,subst_matMul,subst_rectBlocks,subst_blockBases]
  · ipra_rw [zero_mul b] using [subst_matEq,subst_matMul]
    exact matEq_zero_rows _ _ _
  · ipra_step [ih,hi] using [subst_matEq,subst_matMul,subst_rectBlocks,subst_blockBases]
    ipra_rw [rectBlocks_succ,rectBlocks_succ,blockBases_succ,succ_mul,succ_mul]
      using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_congr_right _ _ _ _ (block_rows _ _ _ _))
      (directSum_product ih (rows.allOpen.wk.wk.impE hi))

theorem integral_of_block_frames {X r : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (width : Γ ⊢[PRAAx] le m b)
    (h : Γ ⊢[PRAAx] blockFrames p A F b m N)
    (test : Γ ⊢[PRAAx] integralRect p (matMul (blockBases F m N) X (N*m) (N*m) r) (N*m) r) :
    Γ ⊢[PRAAx] integralRect p (matMul (rectBlocks A b m N) X (N*b) (N*m) r) (N*b) r :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_left X _ _ _ (matEq_symm (span_product hp width h)))
    (integral_readout hp (span_integral A N hp width) test)

#print axioms directSum_integral
#print axioms span_integral
#print axioms span_product
#print axioms integral_of_block_frames

end LeanProofs.IPRA.Analysis.RationalImageIntersection
