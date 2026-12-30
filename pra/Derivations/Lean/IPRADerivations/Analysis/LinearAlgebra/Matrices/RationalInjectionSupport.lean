import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorPieces

/-! # Support of insertions into a tensor product

Inserting a fixed vector preserves the inner coordinate. For a
standard vector the outer coordinate is fixed as well, so the entry
can be nonzero only at the indicated position in the chosen block. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (multiply_zero_left multiply_zero_right rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero)
open RationalKroneckerProduct (kron_quo_lt lt_factor_right matKron_read)
open RationalMatrixAlgebra (cell_congr identityMat identityMat_at identityMat_off)
open RationalPositiveDefiniteInverse (stdBasisVec stdBasisVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r b c i j k : PTm n}

theorem insert_entry (x : PTm n) (hj : Γ ⊢[PRAAx] lt j (r*b)) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] cell (insert x r b) j k ≐
      multiply (cell x (quo j b) zero) (cell (identityMat b) (rem j b) k) := by
  have d := div_mod_at (x := j) (lt_factor_right hj)
  have col : Γ ⊢[PRAAx] b*zero+k ≐ k :=
    (congrAdd (mul_zero b) (.eqRefl k)).eqTrans (zero_add k)
  exact (cell_congr (.eqRefl _) d.andE₁ col.eqSymm).eqTrans
    (matKron_read x (identityMat b) r one b b _ _ zero k (kron_quo_lt hj)
      d.andE₂ (zero_lt_succ zero) hk)

theorem insert_support (x : PTm n) (hj : Γ ⊢[PRAAx] lt j (r*b)) (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] rationalEq (cell (insert x r b) j k) scalarZero ⋎ (rem j b ≐ k) := by
  ipra_cases eq_or_ne (rem j b) k as [hit,miss] with [hj,hk]
  · exact .orI₂ hit
  · have off := identityMat_off b _ _ (div_mod_at (x := j) (lt_factor_right hj)).andE₂ hk miss
    exact .orI₁ (rationalEq_of_eq ((insert_entry x hj hk).eqTrans
      ((multiply_congr (.eqRefl _) off).eqTrans (multiply_zero_right _))))

theorem inject_entry (hi : Γ ⊢[PRAAx] lt i c) (hj : Γ ⊢[PRAAx] lt j (c*b))
    (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] cell (inject c b i) j k ≐
      multiply (cell (identityMat c) (quo j b) i) (cell (identityMat b) (rem j b) k) :=
  (insert_entry (stdBasisVec c i) hj hk).eqTrans
    (multiply_congr ((stdBasisVec_at c i _ (kron_quo_lt hj)).eqTrans
      (identityMat_at c _ i (kron_quo_lt hj) hi).eqSymm) (.eqRefl _))

theorem inject_support (hi : Γ ⊢[PRAAx] lt i c) (hj : Γ ⊢[PRAAx] lt j (c*b))
    (hk : Γ ⊢[PRAAx] lt k b) :
    Γ ⊢[PRAAx] rationalEq (cell (inject c b i) j k) scalarZero ⋎ (j ≐ i*b+k) := by
  ipra_cases insert_support (stdBasisVec c i) hj hk as [z,hrem] with [hi,hj,hk]
  · exact .orI₁ z
  ipra_cases eq_or_ne (quo j b) i as [hit,miss] with [hi,hj,hk,hrem]
  · have d := div_mod_at (x := j) (lt_factor_right hj)
    exact .orI₂ (d.andE₁.eqTrans
      (congrAdd ((congrMul (.eqRefl b) hit).eqTrans (mul_comm b i)) hrem))
  · have off := identityMat_off c _ _ (kron_quo_lt hj) hi miss
    exact .orI₁ (rationalEq_of_eq ((inject_entry hi hj hk).eqTrans
      ((multiply_congr off (.eqRefl _)).eqTrans (multiply_zero_left _))))

#print axioms insert_entry
#print axioms insert_support
#print axioms inject_entry
#print axioms inject_support

end LeanProofs.IPRA.Analysis.RationalTensorColumn
