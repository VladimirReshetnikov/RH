import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalApplication
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Pullback of a functional pairing on one column

A rectangular map need only intertwine multiplication by the given
column and its image. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra (matMul matEq matEq_trans matEq_symm matMul_replace_right matMul_assoc)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d F f h L X : PTm n}

theorem apply_pullback (R : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (alg' : Γ ⊢[PRAAx] isCommRatAlg F f h)
    (law : Γ ⊢[PRAAx] matEq (matMul (regRep E d (matMul L X d h one)) L d d h)
      (matMul L (regRep F h X) d h h) d h) :
    Γ ⊢[PRAAx] matEq (matMul (form F h (matMul R L one d h)) X h h one)
      (matMul (matMul (transpose L d h) (form E d R) h d d) (matMul L X d h one) h d one)
      h one := by
  let A := regRep E d (matMul L X d h one)
  have row := matEq_trans (matMul_replace_right R one (matEq_symm law))
    (matEq_symm (matMul_assoc R A L one d d h))
  have left := matEq_trans (apply_form (matMul R L one d h) X alg')
    (matEq_trans (transpose_congr_matEq row) (transpose_matMul (matMul R A one d d) L one d h))
  exact matEq_trans left (matEq_symm
    (matMul_replace_right (transpose L d h) h (apply_form R (matMul L X d h one) alg)))

#print axioms apply_pullback

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
