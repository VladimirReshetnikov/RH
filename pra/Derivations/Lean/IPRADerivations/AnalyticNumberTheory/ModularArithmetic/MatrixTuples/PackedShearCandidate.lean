import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearFlagChoice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift

/-! # A finite list of candidate frames for a projector plane

Each residue matrix modulo p^(2D), where D = 3e+k, supplies a Smith
frame by lifting the entries to natural numbers. The test uses the
original projector. Its own residue matrix supplies a successful index
because the square relation survives at precision 2D and both exclusions
survive at precision D. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockMatrices (subMat subst_subMat)
open RationalLocalSmith (smithL smithLinv subst_smithL subst_smithLinv)
open RationalMatrixAlgebra (integralRect matMul identityMat)
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalSignedInteger (natCode)
open RationalSlicedFrame
open RationalSmithCut (cut subst_cut)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k m A A' b r B C D U : PTm n}

def shearCandidateSize (p e k m : PTm n) :=
  let D := e+(e+(e+k))
  size (pw p (D+D)) m m

def shearCandidateLift (p e k m z : PTm n) :=
  let D := e+(e+(e+k))
  rationalLift (pw p (D+D)) m m z

def shearCandidateWidth (p e k m z : PTm n) :=
  cut p (shearCandidateLift p e k m z) m (e+(e+(e+k)))

def shearCandidateB (p e k m z : PTm n) :=
  subMat (smithLinv p (shearCandidateLift p e k m z) m m) zero zero m
    (shearCandidateWidth p e k m z)

def shearCandidateC (p e k m z : PTm n) :=
  subMat (smithL p (shearCandidateLift p e k m z) m m) zero zero
    (shearCandidateWidth p e k m z) m

def shearCandidateD (p e k m z : PTm n) :=
  let b := shearCandidateWidth p e k m z
  subMat (smithLinv p (shearCandidateLift p e k m z) m m) zero b m (monus m b)

def shearCandidateU (p e k m z : PTm n) :=
  let b := shearCandidateWidth p e k m z
  subMat (smithL p (shearCandidateLift p e k m z) m m) b zero (monus m b) m

def shearCandidate (p e k A m z : PTm n) :=
  let b := shearCandidateWidth p e k m z
  le one b ⋏ lt b m ⋏ strongPlane p e k A m b (monus m b)
    (shearCandidateB p e k m z) (shearCandidateC p e k m z)
    (shearCandidateD p e k m z) (shearCandidateU p e k m z)

ipra_subst shearCandidateSize [subst_size,subst_ap2]
ipra_subst shearCandidateLift [subst_rationalLift,subst_ap2]
ipra_subst shearCandidateWidth [subst_cut,subst_shearCandidateLift]
ipra_subst shearCandidateB [subst_subMat,subst_smithLinv,subst_shearCandidateLift,subst_shearCandidateWidth]
ipra_subst shearCandidateC [subst_subMat,subst_smithL,subst_shearCandidateLift,subst_shearCandidateWidth]
ipra_subst shearCandidateD [subst_subMat,subst_smithLinv,subst_shearCandidateLift,subst_shearCandidateWidth,subst_ap2]
ipra_subst shearCandidateU [subst_subMat,subst_smithL,subst_shearCandidateLift,subst_shearCandidateWidth,subst_ap2]
ipra_subst shearCandidate [subst_strongPlane,subst_shearCandidateWidth,subst_ap2,
  subst_shearCandidateB,subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU]

theorem shearCandidate_localPack (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (sq : let D := e+(e+(e+k))
      Γ ⊢[PRAAx] modAt p (D+D) (matMul A A m m m) (scaleMat (natCode (pw p e)) A m m) m m)
    (pos : Γ ⊢[PRAAx] neg (bound p A m m (ZT.ofNat (e+(e+(e+k))))))
    (proper : Γ ⊢[PRAAx] neg (modAt p (e+(e+(e+k))) A
      (scaleMat (natCode (pw p e)) (identityMat m) m m) m m)) :
    let D := e+(e+(e+k))
    let z := localPack p (D+D) m m A
    Γ ⊢[PRAAx] lt z (shearCandidateSize p e k m) ⋏ shearCandidate p e k A m z := by
  intro D z
  have hz := localPack_lt (D+D) m m A hp
  have il := integral_rationalLift (pw p (D+D)) m m z hp
  have h := modAt_of_localPack_eq hp il ia (localPack_rationalLift_self hp hz)
  have q := lowerAt (le_add_right D D) h
  have sq' := transAt hp (leftAt hp il h) (transAt hp (rightAt hp h ia)
    (transAt hp sq (scaleAt (pw p e) hp (symmAt hp h))))
  have f := smith_plane (e := e) (k := e+k) hp il sq'
    (.impI (pos.wk.impE (transfer hp.wk .hyp0 q.wk)))
    (.impI (proper.wk.impE (transAt hp.wk (symmAt hp.wk q.wk) .hyp0)))
  exact .andI hz (.andI f.andE₁ (.andI f.andE₂.andE₁
    (strongPlane.congr hp (strongPlane.of_deeper hp f.andE₂.andE₂) q)))

theorem shearCandidate_same (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ia' : Γ ⊢[PRAAx] integralRect p A' m m)
    (f : Γ ⊢[PRAAx] strongPlane p e k A m b r B C D U)
    (f' : Γ ⊢[PRAAx] strongPlane p e k A' m b r B C D U) :
    Γ ⊢[PRAAx] Fm.iff (shearCandidate p e k A m z) (shearCandidate p e k A' m z) := by
  let c := shearCandidateWidth p e k m z
  have h := strongPlane.same_frames c (monus m c)
    (shearCandidateB p e k m z) (shearCandidateC p e k m z)
    (shearCandidateD p e k m z) (shearCandidateU p e k m z) hp ia ia' f f'
  dsimp only [shearCandidate]
  exact .andI
    (.impI (.andI Prf.hyp0.andE₁ (.andI Prf.hyp0.andE₂.andE₁ (h.wk.iffMp Prf.hyp0.andE₂.andE₂))))
    (.impI (.andI Prf.hyp0.andE₁ (.andI Prf.hyp0.andE₂.andE₁ (h.wk.iffMpr Prf.hyp0.andE₂.andE₂))))

#print axioms shearCandidate_localPack
#print axioms shearCandidate_same

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
