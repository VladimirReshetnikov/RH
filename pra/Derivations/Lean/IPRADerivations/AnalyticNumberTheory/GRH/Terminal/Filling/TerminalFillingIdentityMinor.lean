import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMinorAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalWeylCoefficientSplit
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-!
# Exact identity specialization of a selected Weyl minor

Select the minor of the actual identity matrix, or act by the identity
on the actual matrix before selecting. Both calculations give the
original scalar determinants, with the selected row order intact.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingIdentityMinor

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (dot_column columnVector column_vector_at)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup)
open GaussianRationalRightInverseRank (identityCells identityRow identity_dot)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable subst_minorTable minor_at)
open TerminalWeylCoefficientSplit
  (identityMinor identityMinorTable subst_identityMinorTable identity_minor_lookup)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem original_identity_cells (b : PTm n) : Γ ⊢[PRAAx] identityCells (identityTable b) b := by
  unfold identityCells identityRow
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift]
  exact (recode_congr (identity_lookup _ _ (var 0) Prf.hyp1 Prf.hyp0)).eqTrans
    (recode_eq _ (delta_canonical _ (var 0)))

theorem identity_product_at (A b width i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j width) :
    Γ ⊢[PRAAx] cell (rightMap (identityTable b) A b b width) i j ≐ recode (cell A i j) := by
  let I := identityTable b
  exact (right_map_cell I A b b width i j hi hj).eqTrans
    ((dot_column I A b i j).eqSymm.eqTrans
      ((identity_dot I b (columnVector A b j) i (original_identity_cells b) hi).eqTrans
        (recode_congr (column_vector_at A b i j hi))))

/-- The tensor splitting entry is the selected minor of the actual identity action. -/
theorem selected_identity_minor (P Q b h : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h b) (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] scalarDet (minorTable (identityTable b) P Q b h) h ≐ identityMinor P Q h := by
  have hP := hp.shift.shift; have hQ := hq.shift.shift
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hP hQ ⊢
  exact equal_values_of_recode_equal _ _ (recode_congr
    ((minor_at (identityTable _) _ _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0
        (selection_in_at hP.wk.wk Prf.hyp1)).eqTrans
      ((recode_congr (identity_lookup _ (entry _ (var 1)) (entry _ (var 0))
          (selection_in_at hP.wk.wk Prf.hyp1) (selection_in_at hQ.wk.wk Prf.hyp0))).eqTrans
        ((recode_eq _ (delta_canonical _ _)).eqTrans
          (identity_minor_lookup _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm))))

/-- The minor on the product with the identity has the value of the original selected minor. -/
theorem selected_identity_product (A P Q b h : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h b) (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] scalarDet (minorTable (rightMap (identityTable b) A b b b) P Q b h) h ≐
      scalarDet (minorTable A P Q b h) h := by
  have hP := hp.shift.shift; have hQ := hq.shift.shift
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hP hQ ⊢
  let Z := rightMap (identityTable (Syn.shift (Syn.shift b))) (Syn.shift (Syn.shift A))
    (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift b))
  exact equal_values_of_recode_equal _ _ (recode_congr
    ((minor_at Z _ _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0
        (selection_in_at hP.wk.wk Prf.hyp1)).eqTrans
      ((recode_congr (identity_product_at _ _ _ _ _
          (selection_in_at hP.wk.wk Prf.hyp1) (selection_in_at hQ.wk.wk Prf.hyp0))).eqTrans
        ((recode_eq _ (GaussianTranslatedNonconstant.recode_canonical _)).eqTrans
          (minor_at _ _ _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0
            (selection_in_at hP.wk.wk Prf.hyp1)).eqSymm))))

theorem selected_identity_product_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (selectionIn (var 1) (var 4) (var 3) ⟶ selectionIn (var 2) (var 4) (var 3) ⟶
      scalarDet (minorTable (rightMap (identityTable (var 3)) (var 0) (var 3) (var 3) (var 3))
        (var 1) (var 2) (var 3) (var 4)) (var 4) ≐
        scalarDet (minorTable (var 0) (var 1) (var 2) (var 3) (var 4)) (var 4)) :=
  closeUniv 5 (.impI (.impI (selected_identity_product _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingIdentityMinor
