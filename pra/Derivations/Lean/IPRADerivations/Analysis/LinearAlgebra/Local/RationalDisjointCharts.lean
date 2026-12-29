import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareZeroChart

/-! # Combining square-zero maps in disjoint split charts

The two charts can have different widths. Their maps act independently
on the two images and vanish on any common kernel of the retractions.
The images need not span the ambient space. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd subst_matAdd integralRect_matAdd zeroMat)
open RationalMatrixAlgebra
open RationalRadicalConjugacy (compress embed subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m b d r B C F D Y Z W : PTm n}

def chartSum (B C F D Y Z m b d : PTm n) :=
  matAdd (embed B C Y m b b) (embed F D Z m d d) m m

ipra_subst chartSum [subst_matAdd,subst_embed]

theorem chartSum_kills (B F Y Z : PTm n)
    (cw : Γ ⊢[PRAAx] matEq (matMul C W b m r) (zeroMat b r) b r)
    (dw : Γ ⊢[PRAAx] matEq (matMul D W d m r) (zeroMat d r) d r) :
    Γ ⊢[PRAAx] matEq (matMul (chartSum B C F D Y Z m b d) W m m r) (zeroMat m r) m r := by
  unfold chartSum embed
  ipra_mat_expr [cw,dw]

theorem chartSum_compress (Y Z : PTm n)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (df : Γ ⊢[PRAAx] matEq (matMul D F d m d) (identityMat d) d d)
    (cf : Γ ⊢[PRAAx] matEq (matMul C F b m d) (zeroMat b d) b d)
    (db : Γ ⊢[PRAAx] matEq (matMul D B d m b) (zeroMat d b) d b) :
    let X := chartSum B C F D Y Z m b d
    Γ ⊢[PRAAx] matEq (compress C B X m b b) Y b b ⋏ matEq (compress D F X m d d) Z d d := by
  dsimp only [chartSum,compress,embed]
  refine .andI ?_ ?_
  · ipra_mat_expr [cb,cf]
  · ipra_mat_expr [df,db]

theorem embed_mul_zero (B D Y Z : PTm n)
    (cf : Γ ⊢[PRAAx] matEq (matMul C F b m d) (zeroMat b d) b d) :
    Γ ⊢[PRAAx] matEq (matMul (embed B C Y m b b) (embed F D Z m d d) m m m)
      (zeroMat m m) m m := by
  unfold embed
  ipra_mat_expr [cf]

theorem disjoint_charts (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iF : Γ ⊢[PRAAx] integralRect p F m d) (iD : Γ ⊢[PRAAx] integralRect p D d m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b) (iz : Γ ⊢[PRAAx] integralRect p Z d d)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (df : Γ ⊢[PRAAx] matEq (matMul D F d m d) (identityMat d) d d)
    (cf : Γ ⊢[PRAAx] matEq (matMul C F b m d) (zeroMat b d) b d)
    (db : Γ ⊢[PRAAx] matEq (matMul D B d m b) (zeroMat d b) d b)
    (yy : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b)
    (zz : Γ ⊢[PRAAx] matEq (matMul Z Z d d d) (zeroMat d d) d d) :
    let X := chartSum B C F D Y Z m b d
    Γ ⊢[PRAAx] integralRect p X m m ⋏ matEq (matMul X X m m m) (zeroMat m m) m m ⋏
      matEq (compress C B X m b b) Y b b ⋏ matEq (compress D F X m d d) Z d d := by
  dsimp only [chartSum]
  have ix := integralRect_matAdd _ _ _ _ _ hp (embed_integral hp ib ic iy) (embed_integral hp iF iD iz)
  refine .andI ix (.andI ?_ (chartSum_compress Y Z cb df cf db))
  ipra_mat_expr [embed_square_zero cb yy,embed_square_zero df zz,
    embed_mul_zero B D Y Z cf,embed_mul_zero F C Z Y db]

#print axioms chartSum_kills
#print axioms chartSum_compress
#print axioms embed_mul_zero
#print axioms disjoint_charts

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
