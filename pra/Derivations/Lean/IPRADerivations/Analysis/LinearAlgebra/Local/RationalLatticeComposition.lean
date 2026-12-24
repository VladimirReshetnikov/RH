import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # Composing integral changes of lattice generators

The reverse change uses the two reverse matrices in the opposite
order. A common dilation preserves both witnesses. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integer_identity integer_mul)
open RationalMatrixAlgebra (identityMat matEq matEq_symm matEq_trans matMul matMul_assoc
  matMul_congr_left matMul_id_right)
open RationalMatrixScaling (scalarMat scaleMat scaleMat_eq_mul_left)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A A' B C d U V W Z : PTm n}

theorem sameLattice_refl (A d : PTm n) :
    Γ ⊢[PRAAx] sameLattice A A d (identityMat d) (identityMat d) :=
  .andI (integer_identity d) (.andI (integer_identity d)
    (.andI (matMul_id_right A d d) (matMul_id_right A d d)))

theorem sameLattice_trans (h : Γ ⊢[PRAAx] sameLattice A B d U V)
    (k : Γ ⊢[PRAAx] sameLattice B C d W Z) :
    Γ ⊢[PRAAx] sameLattice A C d (matMul U W d d d) (matMul Z V d d d) := by
  unfold sameLattice at h k
  ipra_rcases h as ⟨iu,iv,ab,ba⟩
  ipra_rcases k as ⟨iw,iz,bc,cb⟩
  refine .andI (integer_mul iu iw) (.andI (integer_mul iz iv) (.andI ?_ ?_))
  · exact ipra_chain matEq_trans [matEq_symm (matMul_assoc A U W d d d d),
      matMul_congr_left W d d d ab,bc]
  · exact ipra_chain matEq_trans [matEq_symm (matMul_assoc C Z V d d d d),
      matMul_congr_left V d d d cb,ba]

theorem sameLattice_left (h : Γ ⊢[PRAAx] sameLattice A B d U V)
    (eq : Γ ⊢[PRAAx] matEq A A' d d) :
    Γ ⊢[PRAAx] sameLattice A' B d U V :=
  sameLattice_symm (sameLattice_right (sameLattice_symm h) eq)

theorem sameLattice_scale (b : PTm n) (h : Γ ⊢[PRAAx] sameLattice A B d U V) :
    Γ ⊢[PRAAx] sameLattice (scaleMat (natCode b) A d d) (scaleMat (natCode b) B d d) d U V := by
  have k := sameLattice_image (scalarMat (natCode b) d) h
  exact sameLattice_right (sameLattice_left k (matEq_symm (scaleMat_eq_mul_left _ A d d)))
    (matEq_symm (scaleMat_eq_mul_left _ B d d))

#print axioms sameLattice_refl
#print axioms sameLattice_trans
#print axioms sameLattice_left
#print axioms sameLattice_scale

end LeanProofs.IPRA.Analysis.RationalCosetCode
