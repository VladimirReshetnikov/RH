import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResponseCounts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearTestRows

/-! # The radical row test on a local Smith plane

The matrix A specifies the scaled projector. The assumptions refer
to A, the ambient action K, and the common response multiplier H.
The cut, the two compressed actions and their counts are derived. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 22900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open PackedRectangle (localPack subst_localPack plane_shear_counts constantShearCounts)
open RationalBlockMatrices (subMat subst_subMat)
open RationalInnerInverse (inRows)
open RationalLocalSmith (smithL smithLinv subst_smithL subst_smithLinv)
open RationalMatrixAlgebra (integralRect matMul identityMat)
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (modAt bound)
open RationalRadicalConjugacy (compress subst_compress)
open RationalSignedInteger (natCode)
open RationalSlicedFrame (allResponses smith_plane)
open RationalSmithCut (cut)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k e H A K d g : PTm n}

def smithAction (p k A K d i s : PTm n) :=
  let C := subMat (smithL p A d d) i zero s d
  let B := subMat (smithLinv p A d d) zero i d s
  localPack p k s s (compress C B K d s s)

ipra_subst smithAction [subst_localPack,subst_compress,subst_subMat,subst_smithL,subst_smithLinv]

theorem smith_shear_counts (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ia : Γ ⊢[PRAAx] integralRect p A d d) (ik : Γ ⊢[PRAAx] integralRect p K d d)
    (sq : let N := e+(e+k)
      Γ ⊢[PRAAx] modAt p (N+N) (matMul A A d d d) (scaleMat (natCode (pw p e)) A d d) d d)
    (pos : Γ ⊢[PRAAx] neg (bound p A d d (ZT.ofNat (e+(e+k)))))
    (proper : Γ ⊢[PRAAx] neg (modAt p (e+(e+k)) A (scaleMat (natCode (pw p e)) (identityMat d) d d) d d))
    (resp : Γ ⊢[PRAAx] allResponses p e k H A K d) :
    let b := cut p A d (e+(e+k))
    let r := monus d b
    let W := smithAction p k A K d zero b
    let T := smithAction p k A K d b r
    Γ ⊢[PRAAx] le one b ⋏ lt b d ⋏ constantShearCounts p (pw p k) b r W T H := by
  ipra_obtain ⟨lo,hi,f⟩ := smith_plane hp ia sq pos proper
  exact .andI lo (.andI hi (plane_shear_counts hp hk ia ik f resp))

theorem smith_shear_rows (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ia : Γ ⊢[PRAAx] integralRect p A d d) (ik : Γ ⊢[PRAAx] integralRect p K d d)
    (sq : let N := e+(e+k)
      Γ ⊢[PRAAx] modAt p (N+N) (matMul A A d d d) (scaleMat (natCode (pw p e)) A d d) d d)
    (pos : Γ ⊢[PRAAx] neg (bound p A d d (ZT.ofNat (e+(e+k)))))
    (proper : Γ ⊢[PRAAx] neg (modAt p (e+(e+k)) A (scaleMat (natCode (pw p e)) (identityMat d) d d) d d))
    (resp : Γ ⊢[PRAAx] allResponses p e k H A K d)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p d one)) :
    let b := cut p A d (e+(e+k))
    let W := smithAction p k A K d zero b
    let T := smithAction p k A K d b (monus d b)
    let m := Tuple.total p d one
    Γ ⊢[PRAAx] inRows (radicalGram p d) (shearTranslate p d b g (pw p k) W T H) m m m := by
  ipra_obtain ⟨lo,hi,counts⟩ := smith_shear_counts hp hk ia ik sq pos proper resp
  exact shearTranslate_rows_of_counts counts lo hi hg

#print axioms smith_shear_counts
#print axioms smith_shear_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
