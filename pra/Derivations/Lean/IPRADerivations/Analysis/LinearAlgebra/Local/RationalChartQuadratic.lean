import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDisjointCharts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEmbedding

/-! # The quadratic term in two disjoint charts

The two row actions determine X K to the required precision.
Multiplication by X on the right then kills the mixed terms and
leaves the embedded quadratic terms from the two charts. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (integralRect_matAdd zeroMat)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixValuation
open RationalRadicalConjugacy (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s m b d B C F D K J L Y Z : PTm n}

theorem chartSum_mul (Y Z U V : PTm n)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (df : Γ ⊢[PRAAx] matEq (matMul D F d m d) (identityMat d) d d)
    (cf : Γ ⊢[PRAAx] matEq (matMul C F b m d) (zeroMat b d) b d)
    (db : Γ ⊢[PRAAx] matEq (matMul D B d m b) (zeroMat d b) d b) :
    Γ ⊢[PRAAx] matEq (matMul (chartSum B C F D Y Z m b d) (chartSum B C F D U V m b d) m m m)
      (chartSum B C F D (matMul Y U b b b) (matMul Z V d d d) m b d) m m := by
  unfold chartSum embed
  ipra_mat_expr [cb,df,cf,db]

theorem chartSum_bound {t : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iF : Γ ⊢[PRAAx] integralRect p F m d) (iD : Γ ⊢[PRAAx] integralRect p D d m)
    (hy : Γ ⊢[PRAAx] bound p Y b b t) (hz : Γ ⊢[PRAAx] bound p Z d d t) :
    Γ ⊢[PRAAx] bound p (chartSum B C F D Y Z m b d) m m t :=
  sum_bound hp (integral_right hp (integral_left hp ib hy) ic)
    (integral_right hp (integral_left hp iF hz) iD)

theorem chartSum_action_right (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iF : Γ ⊢[PRAAx] integralRect p F m d)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b) (iz : Γ ⊢[PRAAx] integralRect p Z d d)
    (ck : Γ ⊢[PRAAx] modAt p s (matMul C K b m m) (matMul J C b b m) b m)
    (dk : Γ ⊢[PRAAx] modAt p s (matMul D K d m m) (matMul L D d d m) d m) :
    Γ ⊢[PRAAx] modAt p s (matMul (chartSum B C F D Y Z m b d) K m m m)
      (chartSum B C F D (matMul Y J b b b) (matMul Z L d d d) m b d) m m :=
  congrAt hp (addAt hp (embed_action_right hp ib iy ck) (embed_action_right hp iF iz dk))
    (matMul_add_left _ _ _ _ _ _) (matEq_refl _ _ _)

theorem chartSum_quadratic (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iF : Γ ⊢[PRAAx] integralRect p F m d) (iD : Γ ⊢[PRAAx] integralRect p D d m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b) (iz : Γ ⊢[PRAAx] integralRect p Z d d)
    (cb : Γ ⊢[PRAAx] matEq (matMul C B b m b) (identityMat b) b b)
    (df : Γ ⊢[PRAAx] matEq (matMul D F d m d) (identityMat d) d d)
    (cf : Γ ⊢[PRAAx] matEq (matMul C F b m d) (zeroMat b d) b d)
    (db : Γ ⊢[PRAAx] matEq (matMul D B d m b) (zeroMat d b) d b)
    (ck : Γ ⊢[PRAAx] modAt p s (matMul C K b m m) (matMul J C b b m) b m)
    (dk : Γ ⊢[PRAAx] modAt p s (matMul D K d m m) (matMul L D d d m) d m)
    (yy : Γ ⊢[PRAAx] bound p (matMul (matMul Y J b b b) Y b b b) b b (ZT.ofNat s))
    (zz : Γ ⊢[PRAAx] bound p (matMul (matMul Z L d d d) Z d d d) d d (ZT.ofNat s)) :
    let X := chartSum B C F D Y Z m b d
    Γ ⊢[PRAAx] bound p (matMul (matMul X K m m m) X m m m) m m (ZT.ofNat s) := by
  have ix := integralRect_matAdd _ _ _ _ _ hp (embed_integral hp ib ic iy) (embed_integral hp iF iD iz)
  have h := rightAt hp (chartSum_action_right hp ib iF iy iz ck dk) ix
  exact from_difference hp h (of_equal hp (chartSum_mul _ _ Y Z cb df cf db)
    (chartSum_bound hp ib ic iF iD yy zz))

#print axioms chartSum_mul
#print axioms chartSum_bound
#print axioms chartSum_action_right
#print axioms chartSum_quadratic

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
