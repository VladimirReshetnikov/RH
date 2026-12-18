import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedBlocks

/-! # A common rectangular readout for the filling tests

Keep the twisted rectangular measurements before computing local
row bases. Integrality in a square frame suffices for integrality
of the original measurements on the same input. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open Primes (prime)
open RationalImageIntersection (rectBlocks subst_rectBlocks blockFrames integral_of_block_frames)
open RationalLocalLattice (subst_rowBasis)
open RationalMatrixAlgebra (matMul integralRect subst_matMul subst_integralRect)
open RationalFullRankSolver (blockBases)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalReferenceGram (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d p C Q k f r i V l : PTm n}

private def readBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let e := sndT (sndT (var 1))
  twistedTest (fstT a) (sndT a) (entry (fstT b) (var 0)) (entry (sndT b) (var 0)) (fstT e) (sndT e)

def readList (D d C Q k f r : PTm n) :=
  sequence readBody r (pairT (pairT D d) (pairT (pairT C Q) (pairT k f)))

def readout (D d C Q k f r : PTm n) :=
  rectBlocks (readList D d C Q k f r) (retainedFillingCount D d) (count D d) r

ipra_subst readList
ipra_subst readout [subst_rectBlocks,subst_readList,subst_retainedFillingCount,subst_count]

theorem readList_at (D d C Q k f : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (readList D d C Q k f r) i ≐ twistedTest D d (entry C i) (entry Q i) k f := by
  refine (sequence_decode readBody hi).eqTrans ?_
  ipra_eval [readBody,subst_twistedTest,subst_entry]

theorem readout_frames (p D d C Q k f r : PTm n) :
    Γ ⊢[PRAAx] blockFrames p (readList D d C Q k f r) (testList p D d C Q k f r)
      (retainedFillingCount D d) (count D d) r := by
  unfold blockFrames
  ipra_enter [hi] using [subst_readList,subst_testList,subst_rowBasis,subst_count,
    subst_retainedFillingCount,subst_entry]
  ipra_scope i sh Δ shifting [p,D,d,C,Q,k,f]
  ipra_rw [readList_at D' d' C' Q' k' f' hi] using [subst_rowBasis]
  exact testList_at _ _ _ _ _ _ _ hi

theorem readout_integral (hp : Γ ⊢[PRAAx] prime p)
    (width : Γ ⊢[PRAAx] le (count D d) (retainedFillingCount D d))
    (test : Γ ⊢[PRAAx] integralRect p (matMul (blockBases (testList p D d C Q k f r) (count D d) r)
      V (r*count D d) (r*count D d) l) (r*count D d) l) :
    Γ ⊢[PRAAx] integralRect p (matMul (readout D d C Q k f r)
      V (r*retainedFillingCount D d) (r*count D d) l) (r*retainedFillingCount D d) l :=
  integral_of_block_frames hp width (readout_frames _ _ _ _ _ _ _ _) test

#print axioms readout_frames
#print axioms readout_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
