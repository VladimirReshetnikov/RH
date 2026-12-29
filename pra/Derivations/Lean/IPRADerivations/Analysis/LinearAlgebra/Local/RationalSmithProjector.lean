import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithPlane
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # A scaled projector at finite precision

Apply the Smith cut to (A − cI) A. The first basis columns carry
the scalar action of A and the quotient rows annihilate A, even
if the off-diagonal block is nonzero. No division by c is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalSmithCut

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (subMat)
open RationalLocalSmith (smithL smithLinv)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m N k c : PTm n}

private theorem defect_product (A c X m r : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (matSub A (scaleMat c (identityMat m) m m) m m) X m m r)
      (matSub (matMul A X m m r) (scaleMat c X m r) m r) m r := by
  ipra_mat_expr

theorem projector_columns (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (sq : Γ ⊢[PRAAx] modAt p (N+k) (matMul A A m m m) (scaleMat c A m m) m m) :
    let b := cut p A m N
    let B := subMat (smithLinv p A m m) zero zero m b
    Γ ⊢[PRAAx] modAt p k (matMul A B m m b) (scaleMat c B m b) m b :=
  of_equal hp (matEq_symm (defect_product _ _ _ _ _)) (image_bound hp a
    (of_equal hp (defect_product _ _ _ _ _) sq))

theorem projector_cut (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m m)
    (sq : Γ ⊢[PRAAx] modAt p (N+k) (matMul A A m m m) (scaleMat c A m m) m m)
    (pos : Γ ⊢[PRAAx] neg (bound p A m m (ZT.ofNat N)))
    (proper : Γ ⊢[PRAAx] neg (modAt p k A (scaleMat c (identityMat m) m m) m m)) :
    let b := cut p A m N
    Γ ⊢[PRAAx] le one b ⋏ lt b m ⋏
      modAt p k (matMul A (subMat (smithLinv p A m m) zero zero m b) m m b)
        (scaleMat c (subMat (smithLinv p A m m) zero zero m b) m b) m b ⋏
      bound p (matMul (subMat (smithL p A m m) b zero (monus m b) m) A (monus m b) m m)
        (monus m b) m (ZT.ofNat N) := by
  have lt := cut_lt hp a (of_equal hp (defect_product _ _ _ _ _) sq) proper
  refine .andI (cut_positive hp a pos) (.andI lt (.andI (projector_columns hp a sq)
    (quotient_bound hp a ?_)))
  exact Order.le_of_eq (eq_add_of_le (le_of_lt lt)).eqSymm

#print axioms projector_columns
#print axioms projector_cut

end LeanProofs.IPRA.Analysis.RationalSmithCut
