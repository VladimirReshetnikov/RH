import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameRetractions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceConjugacy

/-! # Exact intertwiners in complementary coordinates

Pulling Y back gives the intertwining equation in both directions.
Clearing the inverse preserves the reverse equation. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (sameTraces sameTraces_intertwine)
open RationalDivision (rationalEq_refl)
open RationalLocalModuleLength (pInvPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a e i A m b r B C D U X Y : PTm n}

theorem frameScale_links (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U)
    (eq : Γ ⊢[PRAAx] matEq X (inScaledFrame p a B C D U m b r Y) m m) :
    let P := frameScale (natCode (pw p a)) B C D U m b r
    let R := returnScale p a B C D U m b r
    Γ ⊢[PRAAx] matEq (matMul P X m m m) (matMul Y P m m m) m m ⋏
      matEq (matMul X R m m m) (matMul R Y m m m) m m ⋏ sameTraces X Y m := by
  intro P R
  let Q := frameScale (pInvPow p a) B C D U m b r
  ipra_obtain ⟨pq,qp⟩ := frameScale_inverse a hp x
  unfold inScaledFrame at eq
  have link : Γ ⊢[PRAAx] matEq (matMul X Q m m m) (matMul Q Y m m m) m m := by
    refine matEq_trans (matMul_congr_left Q m m m eq) ?_
    ipra_mat_mul [pq]
  refine .andI ?_ (.andI ?_ (sameTraces_intertwine link qp pq))
  · exact matEq_trans (matMul_congr_right P m m m eq) (matMul_inverse_pair_left _ _ pq)
  · exact ipra_chain matEq_trans [scaleMat_mul_left _ _ _ _ _ _,
      scaleMat_congr_matEq (rationalEq_refl _) link,matEq_symm (scaleMat_mul_right _ _ _ _ _ _)]

#print axioms frameScale_links

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
