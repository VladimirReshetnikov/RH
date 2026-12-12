import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDirectSum

/-! A split layout determines the determinant of the representative's
enlarged form. Compute it using the old representative, one power
of the scalar per old coordinate, and the tail of the original
unredirected form. Agreement on the tail allows canonical recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open GaussianScalarDeterminantColumnScaling (determinant_scale_columns)
open GaussianScalarDeterminantLastRowTransport (normalized_read_value)
open GaussianRationalValueEquality (subst_valueEqual)
open SpreadNeighborTraceScale (scaled subst_scaled entry)
open SpreadNeighborPadding (agree subst_agree tail_at)
open SpreadNeighborSplitForm (compatible subst_compatible layout)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X A B U V M N L s a b u v : PTm n} {T : PTm 2}

theorem trailing_eq (h : Γ ⊢[PRAAx] le M N) (e : Γ ⊢[PRAAx] agree U V M N) :
    Γ ⊢[PRAAx] trailing V M N ≐ trailing U M N := by
  apply scalar_det_congr
  ipra_enter [hi,hj] with [h,e] using [subst_agree,subst_crop,subst_cell,subst_valueEqual]
  have i := le_trans hi (Common.monus_le_self _ _)
  have j := le_trans hj (Common.monus_le_self _ _)
  have r := tail_at e (offset_lt h hi) (offset_lt h hj) (le_add_right _ _) (le_add_right _ _)
  exact normalized_read_value ((read _ _ i j).eqTrans
    (r.eqSymm.eqTrans (recode_congr (read _ _ i j).eqSymm)))

theorem scale (h : Γ ⊢[PRAAx] scaled X B s M) :
    Γ ⊢[PRAAx] scalarDet X M ≐ qmul (qprod (var 1) M s) (scalarDet B M) := by
  apply determinant_scale_columns
  ipra_enter [hi,hj] with [h] using [subst_scaled,subst_qmul,subst_cell]
  exact entry h hi hj

theorem compatible_det (h : Γ ⊢[PRAAx] le M N) (d : Γ ⊢[PRAAx] compatible A B U V s M N) :
    Γ ⊢[PRAAx] scalarDet V N ≐
      qmul (qmul (qprod (var 1) M s) (scalarDet B M)) (trailing U M N) := by
  ipra_obtain ⟨_,b,e,_,f⟩ := d
  exact (direct_sum h b).eqTrans (qmul_congr (scale f) (trailing_eq h e))

theorem layout_det (l : Γ ⊢[PRAAx] lt zero L) (h : Γ ⊢[PRAAx] le M N)
    (e : Γ ⊢[PRAAx] layout T L M N a b u v s) :
    Γ ⊢[PRAAx] scalarDet (inst2 T zero (pairT one v)) N ≐
      qmul (qmul (qprod (var 1) M s) (scalarDet (inst2 T zero (pairT zero b)) M))
        (trailing (inst2 T zero (pairT one u)) M N) := by
  have w : Γ ⊢[PRAAx] compatible (inst2 T zero (pairT zero a)) (inst2 T zero (pairT zero b))
      (inst2 T zero (pairT one u)) (inst2 T zero (pairT one v)) s M N := by
    ipra_elim e at zero with [l] using [subst_compatible]
  exact compatible_det h w

#print axioms layout_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant
