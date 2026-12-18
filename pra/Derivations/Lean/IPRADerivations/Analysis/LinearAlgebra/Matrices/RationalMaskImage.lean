import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskEnumeration
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm

/-! # The coordinate mask is the range projector of its enumeration -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds embeds_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq multiply_zero_left multiply_zero_right)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero)
open RationalMatrixAlgebra
open RationalNormalForm (normalize_well_formed)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalRowSpanGaussianEmbedding (combinationAt columnBody column_body_at)
open RationalSumSingle (supportedAt sum_value)
open RationalSumZero (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J N t z i j k : PTm n} {w p q : PTm 2}

private theorem image_term (hi : Γ ⊢[PRAAx] lt i N) (j : PTm n) (hk : Γ ⊢[PRAAx] lt k J)
    (p : PTm 2) (z : PTm n) :
    let x := columnData (rows p J N z) (entry (columns p J N z) i) j
    Γ ⊢[PRAAx] inst2 columnBody k x ≐ multiply (cell (identityMat N) (inst2 p k z) i)
      (cell (identityMat N) (inst2 p k z) j) :=
  (column_body_at _ _ _ _).eqTrans (multiply_congr (columns_at p z hi hk) (rows_at p N z j hk))

private theorem image_miss (h : Γ ⊢[PRAAx] embeds p q J N z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (miss : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      neg (inst2 p (var 0) (Syn.shift z) ≐ Syn.shift i ⋏ inst2 p (var 0) (Syn.shift z) ≐ Syn.shift j))) :
    Γ ⊢[PRAAx] cell (matMul (columns p J N z) (rows p J N z) N J N) i j ≐ scalarZero := by
  refine (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans (sum_of_zero columnBody _ _ ?_)
  ipra_enter [hk] with [hi,hj,h] using [subst_embeds,subst_columnData,subst_rows,
    subst_columns,subst_entry,subst_scalarZero]
  have n := miss.allOpen.wk.impE hk
  have a := (embeds_at h hk).andE₁
  ipra_scope k sh Δ shifting [i,j,z]
  refine (image_term hi j' hk p z').eqTrans ?_
  ipra_cases eq_or_ne (inst2 p k z') i' as [e,ne] with [n,a,hi,hj]
  · refine (multiply_congr (.eqRefl _) (identityMat_off _ _ _ a hj ?_)).eqTrans (multiply_zero_right _)
    exact .impI (n.wk.impE (.andI e.wk .hyp0))
  exact (multiply_congr (identityMat_off _ _ _ a hi ne) (.eqRefl _)).eqTrans (multiply_zero_left _)

private theorem image_hit (h : Γ ⊢[PRAAx] embeds p q J N z)
    (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt k J) (e : Γ ⊢[PRAAx] inst2 p k z ≐ i) :
    Γ ⊢[PRAAx] cell (matMul (columns p J N z) (rows p J N z) N J N) i i ≐ scalarOne := by
  have u := identityMat_diag _ _ _ (embeds_at h hk).andE₁ hi e
  have v := (image_term hi i hk p z).eqTrans ((multiply_congr u u).eqTrans
    ((natCode_multiply one one).eqTrans (natCode_congr (one_mul one))))
  refine (matMul_cell _ _ _ _ _ _ _ hi hi).eqTrans
    (sum_value columnBody J k _ _ hk ?_ v (normalize_well_formed _ _ (le_refl one)))
  unfold supportedAt
  ipra_enter [hl,ne] with [hi,hk,e,h] using [subst_embeds,subst_columnData,subst_rows,
    subst_columns,subst_entry,subst_scalarZero]
  ipra_scope l sh Δ shifting [i,z]
  have a := embeds_at h hl
  have b := embeds_at h hk
  refine (image_term hi i' hl p z').eqTrans
    ((multiply_congr (identityMat_off _ _ _ a.andE₁ hi ?_) (.eqRefl _)).eqTrans (multiply_zero_left _))
  ipra_enter [eq] with [a,b,ne,e]
  exact ne.impE (a.andE₂.eqSymm.eqTrans
    ((congrInst2 q (eq.eqTrans e.eqSymm) (.eqRefl _)).eqTrans b.andE₂))

theorem columns_rows (h : Γ ⊢[PRAAx] embeds p q J N z)
    (out : Γ ⊢[PRAAx] included w p J t z) (back : Γ ⊢[PRAAx] covered w p q J N t z) :
    Γ ⊢[PRAAx] matEq (matMul (columns p J N z) (rows p J N z) N J N) (mask (sgB w) N t) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h,out,back] using [subst_embeds,subst_included,subst_covered,
    subst_rows,subst_columns,subst_matMul,subst_mask,subst_cell,subst_rationalEq]
  ipra_scope [i,j] sh Δ shifting [t]
  apply rationalEq_of_eq
  ipra_cases eq_or_ne i j as [e,ne] with [hi,hj,h,out,back]
  · refine (cell_congr (.eqRefl _) (.eqRefl _) e.eqSymm).eqTrans
      (Prf.eqTrans ?_ (cell_congr (.eqRefl _) (.eqRefl _) e))
    ipra_cases eq_or_ne (inst2 w i t') zero as [miss,hit] with [hi,h,out,back]
    · refine Prf.eqTrans (image_miss h hi hi ?_) (mask_omitted hi miss).eqSymm
      ipra_enter [hk,eq] with [out,miss] using [subst_included,neg]
      exact (included_at out hk).impE ((congrInst2 w eq.andE₁ (.eqRefl _)).eqTrans miss)
    have a := covered_at back hi hit
    exact (image_hit h hi a.andE₁ a.andE₂).eqTrans (mask_selected hi hit).eqSymm
  refine Prf.eqTrans (image_miss h hi hj ?_) (diagMat_off _ _ _ _ hi hj ne).eqSymm
  ipra_enter [_hk,eq] with [ne] using [neg]
  exact ne.impE (eq.andE₁.eqSymm.eqTrans eq.andE₂)

#print axioms columns_rows

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
