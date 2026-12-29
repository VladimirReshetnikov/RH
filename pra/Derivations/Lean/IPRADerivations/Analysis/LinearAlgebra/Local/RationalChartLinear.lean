import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDisjointCharts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEmbedding

/-! # Adding linear shear equations in two charts

The equations lift separately to the ambient action and add at the
original precision. Neither splitting nor disjointness is needed for
this linear step. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd integralRect_matAdd)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (modAt addAt congrAt)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s H m b d B C F D K J L Y Z R S : PTm n}

theorem chartSum_integral (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iF : Γ ⊢[PRAAx] integralRect p F m d) (iD : Γ ⊢[PRAAx] integralRect p D d m)
    (ir : Γ ⊢[PRAAx] integralRect p R b b) (is : Γ ⊢[PRAAx] integralRect p S d d) :
    Γ ⊢[PRAAx] integralRect p (chartSum B C F D R S m b d) m m :=
  integralRect_matAdd _ _ _ _ _ hp (embed_integral hp ib ic ir) (embed_integral hp iF iD is)

theorem chartSum_linear (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iF : Γ ⊢[PRAAx] integralRect p F m d) (iD : Γ ⊢[PRAAx] integralRect p D d m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b) (iz : Γ ⊢[PRAAx] integralRect p Z d d)
    (ir : Γ ⊢[PRAAx] integralRect p R b b) (is : Γ ⊢[PRAAx] integralRect p S d d)
    (kb : Γ ⊢[PRAAx] modAt p s (matMul K B m m b) (matMul B J m b b) m b)
    (ck : Γ ⊢[PRAAx] modAt p s (matMul C K b m m) (matMul J C b b m) b m)
    (kf : Γ ⊢[PRAAx] modAt p s (matMul K F m m d) (matMul F L m d d) m d)
    (dk : Γ ⊢[PRAAx] modAt p s (matMul D K d m m) (matMul L D d d m) d m)
    (jy : Γ ⊢[PRAAx] modAt p s (matAdd (matMul J Y b b b)
      (scaleMat (natCode H) (matMul J R b b b) b b) b b) (matMul Y J b b b) b b)
    (lz : Γ ⊢[PRAAx] modAt p s (matAdd (matMul L Z d d d)
      (scaleMat (natCode H) (matMul L S d d d) d d) d d) (matMul Z L d d d) d d) :
    let X := chartSum B C F D Y Z m b d
    let W := chartSum B C F D R S m b d
    Γ ⊢[PRAAx] modAt p s (matAdd (matMul K X m m m)
      (scaleMat (natCode H) (matMul K W m m m) m m) m m) (matMul X K m m m) m m := by
  have l := embed_shear_equation hp ib ic iy ir kb ck jy
  have r := embed_shear_equation hp iF iD iz is kf dk lz
  dsimp only [chartSum]
  refine congrAt hp (addAt hp l r) ?_ ?_ <;> ipra_mat_expr

#print axioms chartSum_integral
#print axioms chartSum_linear

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
