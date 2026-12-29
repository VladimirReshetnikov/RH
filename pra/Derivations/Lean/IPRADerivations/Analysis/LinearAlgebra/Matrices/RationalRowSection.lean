import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct

/-! # Pullback of coordinates along a finite quotient

A class map q may hit the same class many times. Left multiplication
by its row matrix still pulls back the entry at q(i). Selecting one
representative per class is a left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds embeds_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a : PTm 2} {m d w i j k : PTm n}

theorem rows_indicator (q : PTm 2) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d)
    (b : Γ ⊢[PRAAx] lt (inst2 q i w) d) :
    Γ ⊢[PRAAx] cell (rows q m d w) i j ≐ natCode (eqb (inst2 q i w) j) :=
  (rows_at q _ _ _ hi).eqTrans (identityMat_eqb b hj)

theorem pullback_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (b : Γ ⊢[PRAAx] lt (inst2 q i w) d) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (rows q m d w) A m d k) i j) (cell A (inst2 q i w) j) := by
  refine rationalEq_trans (rationalEq_of_eq (matMul_cell_ext hi hj b hj ?_))
    (matEq_at (matMul_id_left A d k) b hj)
  ipra_enter [_hl] with [hi] using [RationalArithmetic.subst_multiply,subst_cell,subst_rows,
    subst_identityMat,subst_inst2]
  exact RationalAlgebra.multiply_congr (rows_at _ _ _ _ hi) (.eqRefl _)

theorem rows_section (sec : Γ ⊢[PRAAx] embeds a q d m w) :
    Γ ⊢[PRAAx] matEq (matMul (rows a d m w) (rows q m d w) d m d) (identityMat d) d d := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [sec] using [subst_embeds,subst_rows,subst_matMul,subst_identityMat,
    subst_rationalEq,subst_cell]
  have e := embeds_at sec hi
  refine rationalEq_trans (select_left _ sec hi hj) (rationalEq_of_eq ?_)
  refine (rows_at _ _ _ _ e.andE₁).eqTrans ?_
  ipra_rw [e.andE₂] using [subst_cell]

theorem pullback_section_at (A : PTm n) (sec : Γ ⊢[PRAAx] embeds a q d m w)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) (b : Γ ⊢[PRAAx] lt (inst2 q i w) d) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (rows q m d w) (matMul (rows a d m w) A d m k) m d k) i j)
      (cell A (inst2 a (inst2 q i w) w) j) :=
  rationalEq_trans (pullback_at _ hi hj b) (select_left _ sec b hj)

#print axioms rows_indicator
#print axioms pullback_at
#print axioms rows_section
#print axioms pullback_section_at

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
