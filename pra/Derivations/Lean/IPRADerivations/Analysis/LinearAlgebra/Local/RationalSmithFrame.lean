import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSlicedFrame
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithProjector

/-! # Complementary local coordinates for the two sides of a projector

The Smith cut and the two slices of its change of basis give all
the frame identities and valuation bounds used by compression. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (subMat)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalSmith (smithL smithLinv local_smith_unimodular_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (bound subst_bound modAt subst_modAt)
open RationalSignedInteger (natCode subst_natCode)
open RationalSmithCut (cut cut_le projector_cut)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k A m B C D U b r : PTm n}

def plane (p e k A m b r B C D U : PTm n) :=
  let N := e+(e+k)
  integralRect p B m b ⋏ integralRect p C b m ⋏ integralRect p D m r ⋏ integralRect p U r m ⋏
    matEq (matMul C B b m b) (identityMat b) b b ⋏ matEq (matMul U D r m r) (identityMat r) r r ⋏
    matEq (matMul C D b m r) (zeroMat b r) b r ⋏ matEq (matMul U B r m b) (zeroMat r b) r b ⋏
    matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m ⋏
    modAt p N (matMul A B m m b) (scaleMat (natCode (pw p e)) B m b) m b ⋏
    bound p (matMul U A r m m) r m (ZT.ofNat N)

ipra_subst plane [subst_integralRect,subst_matEq,subst_matMul,subst_identityMat,subst_zeroMat,
  subst_matAdd,subst_modAt,subst_scaleMat,subst_natCode,subst_ap2,subst_bound]

theorem smith_plane (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (sq : let N := e+(e+k)
      Γ ⊢[PRAAx] modAt p (N+N) (matMul A A m m m) (scaleMat (natCode (pw p e)) A m m) m m)
    (pos : Γ ⊢[PRAAx] neg (bound p A m m (ZT.ofNat (e+(e+k)))))
    (proper : Γ ⊢[PRAAx] neg (modAt p (e+(e+k)) A (scaleMat (natCode (pw p e)) (identityMat m) m m) m m)) :
    let b := cut p A m (e+(e+k))
    let r := monus m b
    let L := smithL p A m m
    let V := smithLinv p A m m
    Γ ⊢[PRAAx] le one b ⋏ lt b m ⋏ plane p e k A m b r
      (subMat V zero zero m b) (subMat L zero zero b m)
      (subMat V zero b m r) (subMat L b zero r m) := by
  ipra_obtain ⟨lo,hi,ab,ua⟩ := projector_cut hp ia sq pos proper
  have inv := local_smith_unimodular_left p A m m hp ia
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,cd,ub,part⟩ := frame inv (eq_add_of_le (le_of_lt hi))
  exact ipra_and [lo,hi,ib,ic,id,iu,cb,ud,cd,ub,part,ab,ua]

#print axioms smith_plane

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
