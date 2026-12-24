import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage

/-! # Equal cyclic products after matching two units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul isCommRatAlg)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E e S d n b c U V η θ w : PTm k}

theorem scaled_live (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (hb : Γ ⊢[PRAAx] le one b) (lu : Γ ⊢[PRAAx] neg (vecZero U d)) :
    Γ ⊢[PRAAx] neg (vecZero (scaleMat (natCode b) U d one) d) := by
  refine preimage_live (E := E) (X := e) hb lu ?_
  ipra_alg_expr comm

/-- Use the unit w to compensate for the difference between the two
normalized products. Each denominator scales the opposite column. -/
theorem adjusted_orbit (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (unit : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one)
    (u : Γ ⊢[PRAAx] matEq (orbitProduct E e S d U n)
      (scaleMat (natCode (pw b n)) η d one) d one)
    (v : Γ ⊢[PRAAx] matEq (orbitProduct E e S d V n)
      (scaleMat (natCode (pw c n)) θ d one) d one)
    (link : Γ ⊢[PRAAx] matEq (algMul E d η (orbitProduct E e S d w n)) θ d one) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d (scaleMat (natCode b) V d one) n)
      (orbitProduct E e S d (algMul E d (scaleMat (natCode c) U d one) w) n) d one := by
  have h := orbitProduct_scale n c U comm act unit
  refine matEq_trans (orbitProduct_scale n b V comm act unit) ?_
  refine matEq_trans ?_ (orbitProduct_mul n _ w comm act)
  ipra_alg_expr comm with [h,u,v,link]
  rw [h,u,v,← link]
  ring

#print axioms scaled_live
#print axioms adjusted_orbit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
