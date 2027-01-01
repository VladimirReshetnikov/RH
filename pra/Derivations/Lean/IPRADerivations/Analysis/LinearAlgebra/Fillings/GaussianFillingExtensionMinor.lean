import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialSelectors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors
import IPRADerivations.Foundations.TableEntries
import IPRADerivations.Core.Chain

/-! # Minors in an enlarged ambient space

Selectors inside the original square see only its entries. Selecting
the entire square therefore recovers the original determinant, while
a slot of height zero contributes the unit factor. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.Table (sameCells sameCells_at subst_sameCells)
open GaussianInitialSelectors (initialRows subst_initialRows initial_at initial_in)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalValueEquality (value_equal_of_code equal_values_of_recode_equal subst_valueEqual)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable subst_minorTable
  minor_at)
open TerminalFillingProductAction (height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C D P Q r s h i : PTm n}

theorem minor_grow (e : Γ ⊢[PRAAx] sameCells A C r r) (hr : Γ ⊢[PRAAx] le r s)
    (hp : Γ ⊢[PRAAx] selectionIn P h r) (hq : Γ ⊢[PRAAx] selectionIn Q h r) :
    Γ ⊢[PRAAx] scalarDet (minorTable A P Q s h) h ≐ scalarDet (minorTable C P Q r h) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [e,hr,hp,hq] using [subst_sameCells,subst_selectionIn,subst_minorTable,
    subst_valueEqual,subst_cell]
  have u := selection_in_at hp hi
  have v := selection_in_at hq hj
  apply value_equal_of_code
  exact ipra_chain [minor_at _ _ _ _ _ _ _ hi hj (lt_of_lt_of_le u hr),
    recode_congr (sameCells_at e u v),← minor_at _ _ _ _ _ _ _ hi hj u]

theorem minor_full (e : Γ ⊢[PRAAx] sameCells A C r r) (hr : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] scalarDet (minorTable A (initialRows r) (initialRows r) s r) r ≐ scalarDet C r := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [e,hr] using [subst_sameCells,subst_minorTable,subst_initialRows,
    subst_valueEqual,subst_cell]
  apply equal_values_of_recode_equal
  have u := selection_in_at (initial_in _ _ hr) hi
  exact ipra_chain [recode_congr (minor_at _ _ _ _ _ _ _ hi hj u),
    recode_eq _ (recode_canonical _),
    recode_congr (cell_congr (.eqRefl _) (initial_at _ _ hi) (initial_at _ _ hj)),
    recode_congr (sameCells_at e hi hj)]

theorem factor_empty (A P Q : PTm n) (z : Γ ⊢[PRAAx] height (entry D i) ≐ zero) :
    Γ ⊢[PRAAx] GaussianFillingAction.factor D A P Q i ≐ qone := by
  dsimp only [GaussianFillingAction.factor]
  ipra_rw [z] using [subst_scalarDet,subst_minorTable]
  exact GaussianPolynomialDeterminant.empty_evaluation _ _ _

#print axioms minor_grow
#print axioms minor_full
#print axioms factor_empty

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
