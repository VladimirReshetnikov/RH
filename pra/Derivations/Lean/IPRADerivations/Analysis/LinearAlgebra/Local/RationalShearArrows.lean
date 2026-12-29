import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCrossedBlocks
import IPRADerivations.Core.Conjunction

/-! # Reversing an exact isomorphism between sheared actions

If the forward arrow is (I−M) G, then the return arrow is F (I+M).
Writing the latter as (I−N) G' isolates the new change of coordinates G'.
Both identities hold for arbitrary lifts of the two shear parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra

open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalRadicalConjugacy (embed shear)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p a m b r c t B U X V K L G F z : PTm n}

theorem fractionalMove_inverse (p a z : PTm n)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b) :
    let M := fractionalMove p a B U z m b r
    Γ ⊢[PRAAx] matEq (matMul (complement M m) (shear M m) m m m) (identityMat m) m m ⋏
      matEq (matMul (shear M m) (complement M m) m m m) (identityMat m) m m := by
  intro M
  have sq : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m := by
    unfold M fractionalMove embed
    ipra_mat_expr [ub]
  unfold complement shear
  refine .andI ?_ ?_ <;> ipra_mat_expr [sq]

theorem reverse_intertwining
    (gf : Γ ⊢[PRAAx] matEq (matMul G F m m m) (identityMat m) m m)
    (fg : Γ ⊢[PRAAx] matEq (matMul F G m m m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] matEq (matMul K G m m m) (matMul G L m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul L F m m m) (matMul F K m m m) m m := by
  refine matEq_trans (matEq_symm (matMul_inverse_pair_left (matMul L F m m m) m fg)) ?_
  ipra_mat_mul [matEq_symm act,gf]

theorem shear_arrows (y : PTm n)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b)
    (vx : Γ ⊢[PRAAx] matEq (matMul V X t m c) (zeroMat t c) t c)
    (gf : Γ ⊢[PRAAx] matEq (matMul G F m m m) (identityMat m) m m)
    (fg : Γ ⊢[PRAAx] matEq (matMul F G m m m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] matEq
      (matMul (movedAction K (fractionalMove p a B U z m b r) m) G m m m)
      (matMul G L m m m) m m) :
    let M := fractionalMove p a B U z m b r
    let N := fractionalMove p a X V y m c t
    let G' := crossPlus N F M m
    let F' := crossMinus M G N m
    Γ ⊢[PRAAx] matEq (matMul G' F' m m m) (identityMat m) m m ⋏
      matEq (matMul F' G' m m m) (identityMat m) m m ⋏
      matEq (matMul (movedAction L N m) G' m m m) (matMul G' K m m m) m m ⋏
      matEq (matMul (complement N m) G' m m m) (matMul F (shear M m) m m m) m m ⋏
      matEq (matMul F' (shear N m) m m m) (matMul (complement M m) G m m m) m m := by
  intro M N G' F'
  have im := fractionalMove_inverse p a z ub
  have ix := fractionalMove_inverse p a y vx
  have back := reverse_intertwining gf fg act
  unfold movedAction at back
  unfold G' F' crossPlus crossMinus movedAction
  refine ipra_and [?_,?_,?_,?_,?_]
  · ipra_mat_mul [im.andE₂,fg,ix.andE₂]
  · ipra_mat_mul [ix.andE₁,gf,im.andE₁]
  · ipra_mat_mul [ix.andE₁,back,im.andE₁]
  · ipra_mat_mul [ix.andE₁]
  · ipra_mat_mul [ix.andE₁]

#print axioms fractionalMove_inverse
#print axioms reverse_intertwining
#print axioms shear_arrows

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
