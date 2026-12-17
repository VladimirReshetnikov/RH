import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMinorAction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalWeylCoefficientSplit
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
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRightMapComposition (dot_column columnVector column_vector_at)
open GaussianScalarIdentityDeterminant (identityTable identity_lookup)
open GaussianRationalRightInverseRank (identityCells identityRow identity_dot subst_identityCells subst_identityRow)
open GaussianRationalFiberVandermonde (delta_canonical subst_delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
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

theorem identity_cell {A b i j : PTm n} (ha : Γ ⊢[PRAAx] identityCells A b)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ GaussianRationalFiberVandermonde.delta i j := by
  have row : Γ ⊢[PRAAx] identityRow A b i := by
    ipra_elim ha at i with [hi] using [identityCells]
  ipra_elim row at j with [hj] using [identityRow]

/-- Selection depends only on bounded entries, so an identity
certificate for the matrix suffices even for a noncanonical code. -/
theorem selected_identity_cells (A P Q b h : PTm n)
    (ha : Γ ⊢[PRAAx] identityCells A b)
    (hp : Γ ⊢[PRAAx] selectionIn P h b) (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] scalarDet (minorTable A P Q b h) h ≐ identityMinor P Q h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [ha,hp,hq] using [subst_identityCells,subst_selectionIn,
    subst_minorTable,subst_identityMinorTable,subst_cell]
  have a := selection_in_at hp hi
  have c := selection_in_at hq hj
  have e := identity_cell ha a c
  exact equal_values_of_recode_equal _ _ (recode_congr ((minor_at _ _ _ _ _ _ _ hi hj a).eqTrans
    (e.eqTrans (identity_minor_lookup _ _ _ _ _ hi hj).eqSymm)))

/-- The tensor splitting entry is the selected minor of the actual identity action. -/
theorem selected_identity_minor (P Q b h : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P h b) (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] scalarDet (minorTable (identityTable b) P Q b h) h ≐ identityMinor P Q h :=
  selected_identity_cells _ _ _ _ _ (original_identity_cells b) hp hq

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
