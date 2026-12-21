import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # The Cayley transform of a difference of adjoints

For mutually adjoint M and N the matrices I + (M − N) and I + (N − M)
are adjoints and commute. Consequently they have the same Gram
matrix. A right inverse of the second gives an isometry, without
any positivity assumption on the form. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open RationalGramPullback (metricGram_right_factor metricGram_right_inverse)
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalCyclicAction (commutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G M N C D R m : PTm n}

def adjoints (G M N m : PTm n) :=
  matEq (matMul (transpose M m m) G m m m) (matMul G N m m m) m m

def side (M N m : PTm n) := matAdd (identityMat m) (matSub M N m m) m m

theorem side_adjoint (f : Γ ⊢[PRAAx] adjoints G M N m)
    (g : Γ ⊢[PRAAx] adjoints G N M m) :
    Γ ⊢[PRAAx] adjoints G (side M N m) (side N M m) m := by
  unfold adjoints at f g ⊢
  unfold side
  ipra_mat_expr [f, g]

theorem side_commute (M N m : PTm n) :
    Γ ⊢[PRAAx] commutes (side M N m) (side N M m) m := by
  unfold commutes side
  ipra_mat_expr

theorem equal_gram (f : Γ ⊢[PRAAx] adjoints G C D m)
    (g : Γ ⊢[PRAAx] adjoints G D C m)
    (e : Γ ⊢[PRAAx] commutes C D m) :
    Γ ⊢[PRAAx] matEq (metricGram G C m m) (metricGram G D m m) m m := by
  unfold adjoints at f g
  unfold commutes at e
  unfold metricGram
  ipra_mat_mul [f, g, e]

theorem isometry (f : Γ ⊢[PRAAx] adjoints G M N m)
    (g : Γ ⊢[PRAAx] adjoints G N M m)
    (inv : Γ ⊢[PRAAx] matEq (matMul (side N M m) R m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul (side M N m) R m m m) m m) G m m := by
  have gram := equal_gram (side_adjoint f g) (side_adjoint g f) (side_commute M N m)
  exact matEq_trans (metricGram_right_factor G (side M N m) R m m m)
    (metricGram_right_inverse inv (matEq_symm gram))

#print axioms side_adjoint
#print axioms side_commute
#print axioms equal_gram
#print axioms isometry

end LeanProofs.IPRA.Analysis.RationalCayley
