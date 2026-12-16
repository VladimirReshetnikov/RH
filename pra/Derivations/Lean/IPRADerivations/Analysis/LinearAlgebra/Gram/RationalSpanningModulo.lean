import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingNondegenerate

/-! # Computing a complement modulo the equalizer from a rank factorization -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matMul_sub_right
  matSub_congr_matEq matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V X C S L a b m : PTm n}

theorem spans_of_product
    (h : Γ ⊢[PRAAx] matEq (matMul (matMul (matSub U V a b) X a b m) C a m b)
      (matSub U V a b) a b) :
    Γ ⊢[PRAAx] spansModulo U V X C a b m := by
  let K := matSub (identityMat b) (matMul X C b m b) b b
  let D := matSub U V a b
  have prod := matEq_trans (matEq_symm (matMul_assoc D X C a b m b)) h
  refine matEq_of_matSub_zero (matEq_trans (matEq_symm (matMul_sub_left U V K a b b)) ?_)
  exact matEq_trans (matMul_sub_right D _ _ a b b)
    (matEq_trans (matSub_congr_matEq (matMul_id_right D a b) prod) (matSub_self D a b))

theorem complement_of_factor
    (basis : Γ ⊢[PRAAx] matEq (matMul (matSub U V a b) X a b m) S a m)
    (span : Γ ⊢[PRAAx] matEq (matMul S C a m b) (matSub U V a b) a b)
    (left : Γ ⊢[PRAAx] matEq (matMul L S m a m) (identityMat m) m m) :
    Γ ⊢[PRAAx] spansModulo U V X C a b m ⋏ independentModulo U V X L a b m :=
  .andI (spans_of_product (matEq_trans (matMul_congr_left C a m b basis) span))
    (matEq_trans (matMul_congr_right L m a m basis) left)

#print axioms spans_of_product
#print axioms complement_of_factor

end LeanProofs.IPRA.Analysis.RationalMetricPairing
