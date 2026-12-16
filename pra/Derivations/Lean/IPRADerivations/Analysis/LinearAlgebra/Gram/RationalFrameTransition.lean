import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFormScalar

/-! # The change between two transformations agreeing on a frame -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra
open RationalMetricGraph (form_factor)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y A q t : PTm n}

def transition (X Y q : PTm n) := matMul (ratInv X q) Y q q q

ipra_subst transition [subst_matMul,subst_ratInv]

theorem transition_fixes (nz : Γ ⊢[PRAAx] nonzero (determinant X q))
    (e : Γ ⊢[PRAAx] matEq (matMul X A q q t) (matMul Y A q q t) q t) :
    Γ ⊢[PRAAx] matEq (matMul (transition X Y q) A q q t) A q t := by
  let L := ratInv X q
  refine matEq_trans (matMul_assoc L Y A q q q t) (matEq_trans (matMul_congr_right L q q t (matEq_symm e)) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc L X A q q q t))
    (matEq_trans (matMul_congr_left A q q t (ratInv_mul_left X q nz)) (matMul_id_left A q t))

theorem transition_right (Y : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant X q)) :
    Γ ⊢[PRAAx] matEq (matMul X (transition X Y q) q q q) Y q q :=
  matEq_symm (form_factor Y nz)

#print axioms transition_fixes
#print axioms transition_right

end LeanProofs.IPRA.Analysis.RationalSplitColumn
