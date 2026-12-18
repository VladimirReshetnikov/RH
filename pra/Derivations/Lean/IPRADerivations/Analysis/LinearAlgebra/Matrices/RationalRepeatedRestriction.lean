import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedEntries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerAssociation

/-! # Restriction to equal copies is a Kronecker product -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockSchur (blk subst_blk blk_at matEq_of_blk)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_recode
  multiply_one_right multiply_zero_right)
open RationalKroneckerProduct (matKron subst_matKron matKron_read_pair matKron_congr_matEq
  matKron_assoc matKron_id)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm 2} {A L h R N z a b i j C : PTm n}

private theorem repeated_value (hrep : Γ ⊢[PRAAx] repeatedCell p A L R z a b i j)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] rationalEq (cell A (inst2 p (a*R+i) z) (inst2 p (b*R+j) z))
      (RationalArithmetic.multiply (cell L a b) (cell (identityMat R) i j)) := by
  ipra_cases eq_or_ne i j as [e,ne] with [hrep,hi,hj]
  · refine rationalEq_trans (hrep.andE₁.impE e) (rationalEq_symm ?_)
    exact rationalEq_trans (rationalEq_of_eq
      ((multiply_congr (.eqRefl _) (identityMat_diag _ _ _ hi hj e)).eqTrans (multiply_one_right _)))
      (rationalEq_recode _)
  exact rationalEq_trans (hrep.andE₂.impE ne) (rationalEq_of_eq
    ((multiply_congr (.eqRefl _) (identityMat_off _ _ _ hi hj ne)).eqTrans (multiply_zero_right _)).eqSymm)

private theorem repeated_block (he : Γ ⊢[PRAAx] embeds p q (h*R) N z)
    (hrep : Γ ⊢[PRAAx] repeatedEntries p A L h R z)
    (ha : Γ ⊢[PRAAx] lt a h) (hb : Γ ⊢[PRAAx] lt b h) :
    Γ ⊢[PRAAx] matEq (blk (restriction p A (h*R) N z) a b R)
      (blk (matKron L (identityMat R) h h R R) a b R) R R := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [he,hrep,ha,hb] using [subst_restriction,subst_repeatedEntries,subst_blk,
    subst_embeds,subst_cell,subst_rationalEq,subst_matKron,subst_identityMat]
  refine rationalEq_trans (rationalEq_of_eq (blk_at _ _ _ _ _ _ hi hj)) ?_
  refine rationalEq_trans (restriction_at _ he (Order.mul_add_lt_mul ha hi) (Order.mul_add_lt_mul hb hj)) ?_
  exact rationalEq_trans (repeated_value (repeated_at hrep ha hb hi hj) hi hj) (rationalEq_of_eq
    ((blk_at _ _ _ _ _ _ hi hj).eqTrans (matKron_read_pair _ _ _ _ ha hb hi hj)).eqSymm)

theorem restriction_repeated (he : Γ ⊢[PRAAx] embeds p q (h*R) N z)
    (hrep : Γ ⊢[PRAAx] repeatedEntries p A L h R z) :
    Γ ⊢[PRAAx] matEq (restriction p A (h*R) N z) (matKron L (identityMat R) h h R R) (h*R) (h*R) := by
  apply matEq_of_blk
  ipra_enter [ha,hb] with [he,hrep] using [subst_matEq,subst_restriction,subst_repeatedEntries,
    subst_blk,subst_embeds,subst_matKron,subst_identityMat]
  exact repeated_block he hrep ha hb

theorem restriction_packed (he : Γ ⊢[PRAAx] embeds p q ((h*C)*R) N z)
    (hrep : Γ ⊢[PRAAx] repeatedEntries p A L h (C*R) z) :
    let K := matKron L (identityMat C) h h C C
    Γ ⊢[PRAAx] matEq (restriction p A ((h*C)*R) N z)
      (matKron K (identityMat R) (h*C) (h*C) R R) ((h*C)*R) ((h*C)*R) := by
  have assoc := mul_assoc (Γ := Γ) h C R
  ipra_rw [assoc] at he using [subst_embeds]
  refine matEq_trans ?_ (matEq_symm (matKron_assoc _ _ _ _ _ _ _))
  ipra_rw [assoc] using [subst_matEq,subst_restriction]
  exact matEq_trans (restriction_repeated he hrep)
    (matKron_congr_matEq (matEq_refl _ _ _) (matEq_symm (matKron_id _ _)))

#print axioms restriction_packed

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
