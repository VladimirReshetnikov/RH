import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionEntries
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitShearQuotient

/-! # Quotients of shears fixing the same split frame -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalMatrixTraceAndProjectors (matSub)

namespace OrbitMap

variable {U V : OrbitMap n} {G M R T p b s : PTm n}

def quotient (U V : OrbitMap n) (p b : PTm n) : OrbitMap n :=
  let q := p+(b+p)
  let B := matSub V.column U.column b p
  ⟨transition U.matrix V.matrix q, transitionStep U.matrix U.step V.step q,
    matSub V.row U.row p b,
    matSub (matSub V.corner U.corner p p) (matMul U.row B p b p) p p, B⟩

theorem quotient_allowed (l : Γ ⊢[PRAAx] U.allowed G M R T p b s)
    (r : Γ ⊢[PRAAx] V.allowed G M R T p b s) :
    Γ ⊢[PRAAx] (U.quotient V p b).allowed G M R T p b s := by
  let q := p+(b+p)
  have nz := special_nonzero l.andE₁
  refine .andI (special_transition l.andE₁ r.andE₁)
    (.andI (transition_fixes nz (matEq_trans l.andE₂.andE₁ (matEq_symm r.andE₂.andE₁))) ?_)
  let S := U.quotient V p b
  let X := shear S.row S.corner S.column p b
  have e : Γ ⊢[PRAAx] matEq (matMul U.matrix X q q q) V.matrix q q :=
    matEq_trans (matMul_congr_left X q q q l.andE₂.andE₂)
      (matEq_trans (shear_quotient U.row U.corner U.column V.row V.corner V.column p b)
        (matEq_symm r.andE₂.andE₂))
  let L := ratInv U.matrix q
  refine matEq_trans (matMul_congr_right L q q q (matEq_symm e)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc L U.matrix X q q q q))
    (matEq_trans (matMul_congr_left X q q q (ratInv_mul_left U.matrix q nz)) (matMul_id_left X q q))

#print axioms quotient_allowed

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
