import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAdjointTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameAdjoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceTranslation

/-! # Exchanging the identity tests on a split piece

The same integral change of basis works for all representatives.
Only the frame determines the permutation. Label parameters may
be chosen separately on its two sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 28400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalSlicedFrame
  (frameGram frameDualGram subst_frameGram subst_frameDualGram
    frameScale_integral frameScale_clear_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m h d y z W T j X : PTm n}

def pieceGram (p a m h z : PTm n) :=
  let c := a+one
  let b := shearCandidateWidth p a c m z
  localPack p (signatureDepth a m h) m m
    (frameGram (shearCandidateB p a c m z) (shearCandidateD p a c m z) m b (monus m b))

ipra_subst pieceGram [subst_localPack,subst_signatureDepth,subst_frameGram,
  subst_shearCandidateB,subst_shearCandidateD,subst_shearCandidateWidth,subst_ap2]

def pieceDualGram (p a m h z : PTm n) :=
  let c := a+one
  let b := shearCandidateWidth p a c m z
  localPack p (signatureDepth a m h) m m
    (frameDualGram (shearCandidateC p a c m z) (shearCandidateU p a c m z) m b (monus m b))

ipra_subst pieceDualGram [subst_localPack,subst_signatureDepth,subst_frameDualGram,
  subst_shearCandidateC,subst_shearCandidateU,subst_shearCandidateWidth,subst_ap2]

theorem pieceClass.adjointBasis (h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a m h)) m
      (pieceGram p a m h z) (pieceDualGram p a m h z) :=
  (localPack_frame_adjoint a hp (signatureDepth_pos a m h) c.andE₂.andE₂.andE₂.andE₁.andE₁).andE₁

theorem pieceClass.adjointTest (w v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h)) :
    let q := pw p (signatureDepth a m h)
    let Y := adjoint q m (pieceGram p a m h z) (pieceDualGram p a m h z) X
    let l := keyArgs p a m h z zero zero zero w
    let r := keyArgs p a m h z zero zero zero v
    Γ ⊢[PRAAx] eqb (inst2 targetTag Y r) (inst2 targetTag (unit q m) r) ≐
      eqb (inst2 sourceTag X l) (inst2 sourceTag (unit q m) l) := by
  intro q Y l r
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  have hk := signatureDepth_pos (Γ := Γ) a m h
  ipra_obtain ⟨b,fp,fr⟩ := localPack_frame_adjoint a hp hk f
  exact ipra_chain [Common.congrEqb (targetTag_at p a m h z zero zero zero v Y)
      (targetTag_at p a m h z zero zero zero v (unit q m)),
    adjoint_key_eqb hp hk (frameScale_integral a hp f) (frameScale_clear_integral a hp f)
      b fp fr hx,
    ← Common.congrEqb (sourceTag_at p a m h z zero zero zero w X)
      (sourceTag_at p a m h z zero zero zero w (unit q m))]

#print axioms pieceClass.adjointBasis
#print axioms pieceClass.adjointTest

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
