import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianColumnElimination
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialSelectors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranch

/-! When the height is kept, the selected rows all precede the last
coordinate. Restricting the column elimination to this minor uses the
same external coefficient row and the first h columns. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMinorAction
  (minorTable subst_minorTable minor_at selectionIn subst_selectionIn selection_in_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianColumnElimination (eliminate subst_eliminate pivot_column scaled_column)
open GaussianInitialSelectors (initialRows initial_at subst_initialRows)
open GaussianPolynomialDeterminantTerms (cell one_mul_canonical)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub_canonical)
open GaussianRationalReciprocal (power power_zero)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant
  (scalarDet scalar_det_canonical scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P h m i j : PTm n}

private theorem original_at (A : PTm n) (p : Γ ⊢[PRAAx] selectionIn P h m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (minorTable A (selector P h h m) (initialRows h) (succ m) h) i j ≐
      recode (cell A (entry P i) j) :=
  (minor_at _ _ _ _ _ _ _ hi hj (selection_in_at (selector_valid h p (le_refl _)) hi)).eqTrans
    (recode_congr (cell_congr (.eqRefl _) (selector_prefix P m (le_refl _) hi) (initial_at _ _ hj)))

private theorem kept_at (A : PTm n) (p : Γ ⊢[PRAAx] selectionIn P (succ h) m)
    (fit : Γ ⊢[PRAAx] le (succ h) m) (hi : Γ ⊢[PRAAx] lt i (succ h))
    (hj : Γ ⊢[PRAAx] lt j (succ h)) :
    Γ ⊢[PRAAx] cell (eliminate
        (minorTable A (selector P (succ h) (succ h) m) (initialRows (succ h)) (succ m) (succ h))
        (entry A m) h) i j ≐
      cell (minorTable (eliminate A (entry A m) m) P (initialRows (succ h)) m (succ h)) i j := by
  have row := selection_in_at p hi
  have hr := lt_of_lt_of_le row (le_succ_self _)
  have hc := lt_of_lt_of_le hj (le_trans fit (le_succ_self _))
  refine Prf.eqTrans ?_ ((minor_at _ _ _ _ _ _ _ hi hj row).eqTrans
    (recode_congr (cell_congr (.eqRefl _) (.eqRefl _) (initial_at _ _ hj)))).eqSymm
  have hz := Order.lt_succ_of_le (Γ := Γ) (zero_le h)
  have c := original_at A p hi hz
  have d := original_at A p hi hj
  ipra_cases (eq_or_ne j zero) as [eq,ne] with [hi,hj,hr,hc,c,d]
  · ipra_rw [eq]
    exact (pivot_column _ _ hi).eqTrans (recode_congr (c.eqTrans (pivot_column _ _ hr).eqSymm))
  · refine (scaled_column _ _ hi hj ne).eqTrans
      (Prf.eqTrans ?_ (recode_congr (scaled_column _ _ hr hc ne)).eqSymm)
    exact (qsub_congr ((qmul_congr (.eqRefl _) d).eqTrans (qmul_recode_right _ _))
      ((qmul_congr (.eqRefl _) c).eqTrans (qmul_recode_right _ _))).eqTrans
        (recode_eq _ (qsub_canonical _ _)).eqSymm

/-- An unchanged column of the diagram costs the pivot to the power h−1
with truncated subtraction. This also covers the empty minor. -/
theorem kept_minor (A : PTm n) (p : Γ ⊢[PRAAx] selectionIn P h m) (fit : Γ ⊢[PRAAx] le h m) :
    Γ ⊢[PRAAx] qmul (power (cell A m zero) (pred h))
        (scalarDet (minorTable A (selector P h h m) (initialRows h) (succ m) h) h) ≐
      scalarDet (minorTable (eliminate A (entry A m) m) P (initialRows h) m h) h := by
  ipra_cases (zero_or_succ h) as [empty,pos] with [p,fit]
  · ipra_rw [empty,pred_zero,power_zero]
    refine (one_mul_canonical _ (scalar_det_canonical _ _)).eqTrans (scalar_det_congr _ _ _ ?_)
    unfold scalarCellsEqual
    ipra_enter [hi]
    exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le _) hi))
  · ipra_rw [pos,pred_succ]
    ipra_rw [pos] at p using [subst_selectionIn]
    ipra_rw [pos] at fit
    refine (GaussianColumnElimination.determinant _ (entry A m) (pred h)).eqSymm.eqTrans
      (scalar_det_congr _ _ _ ?_)
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi,hj] with [p,fit] using [subst_eliminate,subst_minorTable,subst_selector,
      subst_initialRows,subst_selectionIn]
    exact value_equal_of_code (kept_at _ p fit hi hj)

#print axioms kept_minor

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
