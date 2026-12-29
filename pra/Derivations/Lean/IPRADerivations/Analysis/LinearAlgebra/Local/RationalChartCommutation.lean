import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDisjointCharts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearEmbedding

/-! # Commuting with an operator acting by scalars in two charts

An intertwining relation passes to an embedded rectangle without loss
of precision. For two scalar actions, each summand of the chart sum
commutes independently, even when the two scalars differ. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalMatrixScaling (scaleMat scaleMat_eq_mul_left scaleMat_eq_mul_right)
open RationalMatrixValuation (modAt transAt symmAt congrAt leftAt rightAt addAt eqAt)
open RationalRadicalConjugacy (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m b r d A K B C F D Y Z S T t u : PTm n}

theorem embed_intertwining (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C r m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b r)
    (ab : Γ ⊢[PRAAx] modAt p k (matMul A B m m b) (matMul B S m b b) m b)
    (ck : Γ ⊢[PRAAx] modAt p k (matMul C K r m m) (matMul T C r r m) r m)
    (yt : Γ ⊢[PRAAx] modAt p k (matMul Y T b r r) (matMul S Y b b r) b r) :
    let X := embed B C Y m b r
    Γ ⊢[PRAAx] modAt p k (matMul X K m m m) (matMul A X m m m) m m :=
  transAt hp (embed_action_right hp ib iy ck)
    (transAt hp (rightAt hp (leftAt hp ib yt) ic) (symmAt hp (embed_action_left hp ic iy ab)))

theorem embed_scalar_commuting (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C r m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b r)
    (ab : Γ ⊢[PRAAx] modAt p k (matMul A B m m b) (scaleMat t B m b) m b)
    (ca : Γ ⊢[PRAAx] modAt p k (matMul C A r m m) (scaleMat t C r m) r m) :
    let X := embed B C Y m b r
    Γ ⊢[PRAAx] modAt p k (matMul X A m m m) (matMul A X m m m) m m :=
  embed_intertwining hp ib ic iy
    (congrAt hp ab (matEq_refl _ _ _) (scaleMat_eq_mul_right t B m b))
    (congrAt hp ca (matEq_refl _ _ _) (scaleMat_eq_mul_left t C r m))
    (eqAt hp (matEq_trans (matEq_symm (scaleMat_eq_mul_right t Y b r)) (scaleMat_eq_mul_left t Y b r)))

theorem chartSum_scalar_commuting (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (ic : Γ ⊢[PRAAx] integralRect p C b m)
    (iF : Γ ⊢[PRAAx] integralRect p F m d) (iD : Γ ⊢[PRAAx] integralRect p D d m)
    (iy : Γ ⊢[PRAAx] integralRect p Y b b) (iz : Γ ⊢[PRAAx] integralRect p Z d d)
    (ab : Γ ⊢[PRAAx] modAt p k (matMul A B m m b) (scaleMat t B m b) m b)
    (ca : Γ ⊢[PRAAx] modAt p k (matMul C A b m m) (scaleMat t C b m) b m)
    (af : Γ ⊢[PRAAx] modAt p k (matMul A F m m d) (scaleMat u F m d) m d)
    (da : Γ ⊢[PRAAx] modAt p k (matMul D A d m m) (scaleMat u D d m) d m) :
    let X := chartSum B C F D Y Z m b d
    Γ ⊢[PRAAx] modAt p k (matMul X A m m m) (matMul A X m m m) m m :=
  congrAt hp (addAt hp (embed_scalar_commuting hp ib ic iy ab ca)
    (embed_scalar_commuting hp iF iD iz af da))
    (matMul_add_left _ _ _ _ _ _) (matEq_symm (matMul_add_right _ _ _ _ _ _))

#print axioms embed_intertwining
#print axioms embed_scalar_commuting
#print axioms chartSum_scalar_commuting

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
