import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # A fixed quotient of a cyclic product with absolute norm one

If the multiplier has norm b^d, its product over a period N has norm
b^(dN). Dividing the product by b^N removes that factor and preserves
fixedness under the cyclic action. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicAction (power)
open RationalCyclicProduct (respects orbitProduct orbitProduct_norm orbitProduct_fixed)
open RationalIntegralBlocks (integerRect)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm matMul matMul_congr_right identityMat)
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D S N U b η : PTm n}

theorem orbit_quotient_unit (ord : Γ ⊢[PRAAx] orderData E e d D)
    (is' : Γ ⊢[PRAAx] integerRect S d d) (act : Γ ⊢[PRAAx] respects E S d)
    (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (nu : Γ ⊢[PRAAx] norm E d U ≐ pw b d)
    (iη : Γ ⊢[PRAAx] integerRect η d one) (hb : Γ ⊢[PRAAx] le one b)
    (eq : Γ ⊢[PRAAx] matEq (orbitProduct E e S d U N)
      (scaleMat (natCode (pw b N)) η d one) d one) :
    Γ ⊢[PRAAx] norm E d η ≐ one := by
  apply Common.mul_cancel_eq (Common.pos_of_one_le (pw_one_le (pw_one_le hb N) d))
  exact ipra_chain [← norm_scale ord.andE₂.andE₁ iη eq,
    orbitProduct_norm N ord is' act hn period iu, congrAp2 powF (.eqRefl N) nu,
    pw_pow b d N, congrAp2 powF (mul_comm d N) (.eqRefl b),
    ← pw_pow b N d, ← Common.mul_one_right _]

theorem orbit_quotient_fixed (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (unit : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d)
    (hb : Γ ⊢[PRAAx] le one b)
    (eq : Γ ⊢[PRAAx] matEq (orbitProduct E e S d U N)
      (scaleMat (natCode (pw b N)) η d one) d one) :
    Γ ⊢[PRAAx] matEq (matMul S η d d one) η d one := by
  apply cancel_scale (pw_one_le hb N)
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_left (natCode (pw b N)) S η d d one),
    matMul_congr_right S d d one (matEq_symm eq),
    orbitProduct_fixed U comm act unit period,eq]

#print axioms orbit_quotient_unit
#print axioms orbit_quotient_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
