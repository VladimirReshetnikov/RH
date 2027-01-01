import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianCofactorSigns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFinalBlock

/-! # Expanding a determinant at the final diagonal entry

Only the last row must vanish before the pivot. The final column
is unrestricted and the pivot may be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFinalBlock

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_before)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)

open GaussianRationalHorner (qzero qmul qmul_canonical)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms zeroTerms)
open GaussianRationalSyntheticDivision (qone qzero_add qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantLaplace
  (expansionBody expansion_body_at last_row_expansion unitSign unit_sign_congr sign_bit_even)
open GaussianScalarDeterminantLastRowProduct (minorTable subst_minorTable minor_lookup cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W s m i j : PTm n}

theorem leading_minor_at (F : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (minorTable F m m) i j ≐ cell F i j :=
  (minor_lookup _ _ _ _ _ hi hj).eqTrans (cell_congr (.eqRefl _) (.eqRefl _) (slot_before _ _ hj))

theorem last_block_det (F m : PTm n)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift F) (Syn.shift m) (var 0) ≐ qzero)) :
    Γ ⊢[PRAAx] scalarDet F (succ m) ≐ qmul (cell F m m) (scalarDet (minorTable F m m) m) := by
  have vanish : Γ ⊢[PRAAx] zeroTerms expansionBody m (pairT F m) := by
    unfold zeroTerms
    ipra_enter [hj]
    have e := hz.allOpen.wk.impE hj
    exact (expansion_body_at _ _ _).eqTrans ((qmul_congr
      ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _)) (.eqRefl _)).eqTrans (qmul_zero_left _))
  have sign : Γ ⊢[PRAAx] unitSign (m+m) ≐ qone :=
    (unit_sign_congr (by ipra_ring : Γ ⊢[PRAAx] m+m ≐ two*m)).eqTrans (sign_bit_even _ (par_double m))
  exact ipra_chain [last_row_expansion F m,GaussianRationalFiniteSum.sum_succ expansionBody m (pairT F m),
    qadd_congr (sum_zero_of_terms _ _ _ vanish) (expansion_body_at F m m),
    qzero_add _ (qmul_canonical _ _), qmul_congr (qmul_congr sign (.eqRefl _)) (.eqRefl _),
    qmul_associative _ _ _, one_mul_canonical _ (qmul_canonical _ _)]

theorem determinant (blk : Γ ⊢[PRAAx] finalBlock F W s m) :
    Γ ⊢[PRAAx] scalarDet F (succ m) ≐ qmul s (scalarDet W m) := by
  refine (last_block_det F m blk.andE₂.andE₁).eqTrans (qmul_congr (pivot blk) (scalar_det_congr _ _ _ ?_))
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [blk] using [subst_finalBlock,subst_valueEqual,subst_cell,subst_minorTable]
  exact value_equal_of_code ((leading_minor_at _ hi hj).eqTrans (interior blk hi hj))

#print axioms leading_minor_at
#print axioms last_block_det
#print axioms determinant

end LeanProofs.IPRA.Analysis.GaussianFinalBlock
