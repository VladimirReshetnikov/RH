import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDirectPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairSubst
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockBases
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Direct sums of rectangular matrices with prescribed Gram matrices

A list of maps with common dimensions can realize a block metric
without first taking square roots of the individual Gram matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalImageIntersection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalFullRankSolver (blockBases subst_blockBases blockBases_succ)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (matEq_zero_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B G H b c m k N : PTm n}

theorem directSum_gram
    (a : Γ ⊢[PRAAx] matEq (metricGram (identityMat b) A b m) G m m)
    (h : Γ ⊢[PRAAx] matEq (metricGram (identityMat c) B c k) H k k) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (b+c)) (directSum A B b c m k) (b+c) (m+k))
      (blockDiagMat G H m k) (m+k) (m+k) :=
  matEq_trans (metricGram_congr_matEq (matEq_identityMat_blockDiag b c) (matEq_refl _ _ _))
    (matEq_trans (directSum_pairing (A := A) (B := B) (X := A) (Y := B)
      (G := identityMat b) (H := identityMat c) a h) (matEq_symm (block_rows G H m k)))

private def rectStep : PTm 3 :=
  let b := fstT (sndT (var 2))
  let m := sndT (sndT (var 2))
  directSum (var 1) (entry (fstT (var 2)) (var 0)) (var 0*b) b (var 0*m) m

def rectBlocks (A b m N : PTm n) :=
  ap2 (rec2 (zeroMat zero zero) rectStep) N (pairT A (pairT b m))

ipra_subst rectBlocks

theorem rectBlocks_zero (A b m : PTm n) :
    Γ ⊢[PRAAx] rectBlocks A b m zero ≐ zeroMat zero zero := by
  simpa [rectBlocks,subst_zeroMat] using
    rec2_zero (Γ := Γ) (zeroMat zero zero) rectStep (pairT A (pairT b m))

theorem rectBlocks_succ (A b m N : PTm n) :
    Γ ⊢[PRAAx] rectBlocks A b m (succ N) ≐
      directSum (rectBlocks A b m N) (entry A N) (N*b) b (N*m) m := by
  refine (rec2_succ (zeroMat zero zero) rectStep N (pairT A (pairT b m))).eqTrans ?_
  ipra_eval [rectStep,rectBlocks,subst_directSum,subst_entry]

def blockGrams (A G b m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ matEq
    (metricGram (identityMat (Syn.shift b)) (entry (Syn.shift A) (var 0))
      (Syn.shift b) (Syn.shift m)) (entry (Syn.shift G) (var 0)) (Syn.shift m) (Syn.shift m))

ipra_subst blockGrams [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_metricGram,subst_identityMat,
  subst_entry]

theorem blockGrams_at {j : PTm n} (h : Γ ⊢[PRAAx] blockGrams A G b m N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat b) (entry A j) b m) (entry G j) m m := by
  ipra_elim h at j with [hj] using [blockGrams,subst_matEq,subst_metricGram,subst_identityMat,subst_entry]

theorem rectBlocks_gram (h : Γ ⊢[PRAAx] blockGrams A G b m N) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (N*b)) (rectBlocks A b m N) (N*b) (N*m))
      (blockBases G m N) (N*m) (N*m) := by
  ipra_binduct_upto N using [subst_matEq,subst_metricGram,subst_identityMat,subst_rectBlocks,subst_blockBases]
  · ipra_rw [zero_mul m] using [subst_matEq,subst_metricGram,subst_identityMat]
    exact matEq_zero_rows _ _ _
  · ipra_step [ih,hi] with [h] using [subst_blockGrams,subst_matEq,subst_metricGram,
      subst_identityMat,subst_rectBlocks,subst_blockBases]
    ipra_rw [rectBlocks_succ,blockBases_succ,succ_mul,succ_mul] using [subst_matEq,subst_metricGram,subst_identityMat]
    exact directSum_gram ih (blockGrams_at h hi)

#print axioms directSum_gram
#print axioms rectBlocks_gram

end LeanProofs.IPRA.Analysis.RationalImageIntersection
