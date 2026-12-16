import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionFactor

/-! # Two-sided witnesses from a coincidence of transformed columns -/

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
namespace OrbitMap

variable {U V : OrbitMap n} {G M R T p b s X Y A F H t : PTm n}

/-- The left factor is a level shear fixing the reference. The right factor
fixes the source columns. Its level and shear shape need additional data
on the two representatives. -/
def factored (U V : OrbitMap n) (G M R T p b s X Y A t : PTm n) :=
  let q := p+(b+p)
  let L := V.quotient U p b
  let B := rightFactor U.matrix V.matrix X Y q
  L.allowed G M R T p b s ⋏ matEq (matMul B A q q t) A q t ⋏
    matEq (matMul (matMul L.matrix X q q q) B q q q) Y q q

theorem factors (l : Γ ⊢[PRAAx] U.allowed G M R T p b s)
    (r : Γ ⊢[PRAAx] V.allowed G M R T p b s)
    (x : Γ ⊢[PRAAx] nonzero (determinant X (p+(b+p))))
    (f : Γ ⊢[PRAAx] matEq F (matMul X A (p+(b+p)) (p+(b+p)) t) (p+(b+p)) t)
    (h : Γ ⊢[PRAAx] matEq H (matMul Y A (p+(b+p)) (p+(b+p)) t) (p+(b+p)) t)
    (e : Γ ⊢[PRAAx] matEq (matMul U.matrix F (p+(b+p)) (p+(b+p)) t)
      (matMul V.matrix H (p+(b+p)) (p+(b+p)) t) (p+(b+p)) t) :
    Γ ⊢[PRAAx] U.factored V G M R T p b s X Y A t := by
  let q := p+(b+p)
  have u := special_nonzero l.andE₁
  have v := special_nonzero r.andE₁
  refine .andI (quotient_allowed r l) (.andI (rightFactor_fixes u x ?_) (transition_factor Y u v x))
  exact matEq_trans (matMul_congr_right U.matrix q q t (matEq_symm f))
    (matEq_trans e (matMul_congr_right V.matrix q q t h))

#print axioms factors

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
