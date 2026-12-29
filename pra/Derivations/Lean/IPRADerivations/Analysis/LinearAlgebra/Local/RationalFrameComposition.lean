import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneActions

/-! # Composition of diagonal blocks across different local frames

Insert the middle frame between the two factors. For the top
block the right factor needs a small lower-left corner. For the
bottom block the left factor does. All widths are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m b r B C D U F G X Y s t : PTm n}

theorem top_composition (hp : Γ ⊢[PRAAx] prime p)
    (iy : Γ ⊢[PRAAx] integralRect p Y s m) (hf : Γ ⊢[PRAAx] integralRect p F m m)
    (id : Γ ⊢[PRAAx] integralRect p D m r)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress U X G m r t) r t (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k (matMul (compress Y B F m s b) (compress C X G m b t) s b t)
      (compress Y X (matMul F G m m m) m s t) s t := by
  have h := leftAt hp (integralRect_matMul _ _ _ _ _ _ hp iy hf) (stable_columns hp id part corner)
  refine congrAt hp (symmAt hp h) ?_ ?_ <;> unfold compress <;> ipra_mat_mul

theorem bottom_composition (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m t) (hg : Γ ⊢[PRAAx] integralRect p G m m)
    (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (part : Γ ⊢[PRAAx] matEq (matAdd (matMul B C m b m) (matMul D U m r m) m m) (identityMat m) m m)
    (corner : Γ ⊢[PRAAx] bound p (compress Y B F m s b) s b (ZT.ofNat k)) :
    Γ ⊢[PRAAx] modAt p k (matMul (compress Y D F m s r) (compress U X G m r t) s r t)
      (compress Y X (matMul F G m m m) m s t) s t := by
  have h := rightAt hp (stable_rows hp ic part corner) (integralRect_matMul _ _ _ _ _ _ hp hg ix)
  refine congrAt hp (symmAt hp h) ?_ ?_ <;> unfold compress <;> ipra_mat_mul

theorem compressed_identity (hp : Γ ⊢[PRAAx] prime p)
    (iy : Γ ⊢[PRAAx] integralRect p Y s m) (ix : Γ ⊢[PRAAx] integralRect p X m s)
    (sec : Γ ⊢[PRAAx] matEq (matMul Y X s m s) (identityMat s) s s)
    (inv : Γ ⊢[PRAAx] modAt p k F (identityMat m) m m) :
    Γ ⊢[PRAAx] modAt p k (compress Y X F m s s) (identityMat s) s s := by
  refine congrAt hp (compress_at hp iy ix inv) (matEq_refl _ _ _) ?_
  exact matEq_trans (matMul_congr_left X s m s (matMul_id_right Y s m)) sec

#print axioms top_composition
#print axioms bottom_composition
#print axioms compressed_identity

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
