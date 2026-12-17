import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoProduct

/-! # Multiplication and conjugation matrices for w² − w + c = 0 -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra

open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (add multiply negative subst_negative)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra
open RationalTwoByTwo

variable {n : ℕ} {Γ : List (Fm PTm n)}

def companion (c : PTm n) := square scalarZero (negative (natCode c)) scalarOne scalarOne

def conjugation : PTm n := square scalarOne scalarOne scalarZero (negative scalarOne)

def conjugate (c : PTm n) := square scalarOne (natCode c) (negative scalarOne) scalarZero

def unitMatrix : PTm n := square scalarOne scalarZero scalarZero scalarOne

def scaled (c : PTm n) := square (natCode c) scalarZero scalarZero (natCode c)

def basis (c : PTm n) := pair (identityMat two) (companion c)

ipra_subst companion [subst_square,subst_scalarZero,subst_scalarOne,subst_negative,subst_natCode]
ipra_subst conjugation [subst_square,subst_scalarZero,subst_scalarOne,subst_negative]
ipra_subst conjugate [subst_square,subst_scalarZero,subst_scalarOne,subst_negative,subst_natCode]
ipra_subst scaled [subst_square,subst_natCode,subst_scalarZero]
ipra_subst basis [subst_pair,subst_identityMat,subst_companion]

theorem unit_matrix : Γ ⊢[PRAAx] matEq unitMatrix (identityMat (two : PTm n)) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  exact of_entries
    ((at00 _ _ _ _).eqTrans (identityMat_diag _ _ _ low low (.eqRefl _)).eqSymm)
    ((at01 _ _ _ _).eqTrans (identityMat_off _ _ _ low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (identityMat_off _ _ _ high low (Order.ne_symm ne)).eqSymm)
    ((at11 _ _ _ _).eqTrans (identityMat_diag _ _ _ high high (.eqRefl _)).eqSymm)

theorem involution : Γ ⊢[PRAAx] matEq (matMul conjugation conjugation two two two)
    (identityMat (two : PTm n)) two two := by
  refine matEq_trans ?_ unit_matrix
  unfold conjugation unitMatrix
  apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode

theorem norm (c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (conjugate c) (companion c) two two two) (scaled c) two two := by
  unfold conjugate companion scaled
  apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode

theorem conjugate_companion (c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul conjugation (matMul (companion c) conjugation two two two) two two two)
      (conjugate c) two two := by
  let T := square scalarZero (natCode c) scalarOne scalarZero
  have middle : Γ ⊢[PRAAx] matEq (matMul (companion c) conjugation two two two) T two two := by
    unfold companion conjugation T
    apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode
  refine matEq_trans (matMul_congr_right _ _ _ _ middle) ?_
  unfold T conjugation conjugate
  apply RationalTwoByTwo.product <;> unfold dot <;> ipra_natcode

#print axioms involution
#print axioms norm
#print axioms conjugate_companion

end LeanProofs.IPRA.Analysis.RationalQuadratic
