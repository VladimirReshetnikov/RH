import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialSelectors
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDroppedMinor
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranch

/-! # A selected minor after dropping the final row

For a column that gained a box, eliminate with the last row of the
ambient table. This agrees with eliminating inside the selected minor
and removing its pivot column. Keeping both pivot factors gives the
identity even when the pivot vanishes or the smaller column is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open GaussianColumnElimination (eliminate subst_eliminate scaled_column dropped subst_dropped
  dropped_at dropped_det)
open GaussianInitialSelectors (initialRows subst_initialRows initial_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (product_congr_bounded product_recode recodeBody recode_body_at)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub_canonical)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantLaplace (unitSign)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable
  subst_minorTable minor_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P h m i j : PTm n}

def tailSelectors (h : PTm n) := sequence (succ (var 0)) h zero
ipra_subst tailSelectors

theorem tail_at (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (tailSelectors h) i ≐ succ i :=
  sequence_decode (succ (var 0)) hi

theorem tail_in (fit : Γ ⊢[PRAAx] lt h m) :
    Γ ⊢[PRAAx] selectionIn (tailSelectors h) h m := by
  unfold selectionIn
  ipra_enter [hi] with [fit] using [subst_tailSelectors,subst_entry]
  exact lt_congr (tail_at hi).eqSymm (.eqRefl _) (lt_of_le_of_lt hi fit)

private def enlarged (A P h m : PTm n) :=
  minorTable A (selector P h (succ h) m) (initialRows (succ h)) (succ m) (succ h)

private theorem last_at (A : PTm n) (p : Γ ⊢[PRAAx] selectionIn P h m)
    (hj : Γ ⊢[PRAAx] lt j (succ h)) :
    Γ ⊢[PRAAx] cell (enlarged A P h m) h j ≐ recode (cell A m j) := by
  have row := selection_in_at (selector_valid (succ h) p (le_refl _)) (le_refl _)
  exact (minor_at _ _ _ _ _ _ _ (le_refl _) hj row).eqTrans
    (recode_congr (cell_congr (.eqRefl _) (selector_last _ _ (le_refl _)) (initial_at _ _ hj)))

private theorem prefix_at (A : PTm n) (p : Γ ⊢[PRAAx] selectionIn P h m)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j (succ h)) :
    Γ ⊢[PRAAx] cell (enlarged A P h m) i j ≐ recode (cell A (entry P i) j) := by
  have big := lt_of_lt_of_le hi (le_succ_self _)
  have row := selection_in_at (selector_valid _ p (le_refl _)) big
  exact (minor_at _ _ _ _ _ _ _ big hj row).eqTrans (recode_congr
    (cell_congr (.eqRefl _) (selector_prefix _ _ (le_succ_self _) hi) (initial_at _ _ hj)))

private theorem mul_at {a b x y : PTm n} (ha : Γ ⊢[PRAAx] a ≐ recode x)
    (hb : Γ ⊢[PRAAx] b ≐ recode y) : Γ ⊢[PRAAx] qmul a b ≐ qmul x y :=
  ipra_chain [qmul_congr ha hb, qmul_recode_left _ _, qmul_recode_right _ _]

private theorem dropped_cell (A : PTm n) (p : Γ ⊢[PRAAx] selectionIn P h m)
    (fit : Γ ⊢[PRAAx] lt h m) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (dropped (enlarged A P h m) h) i j ≐
      cell (minorTable (eliminate A (entry A m) m) P (tailSelectors h) m h) i j := by
  have first := Order.lt_succ_of_le (Γ := Γ) (zero_le h)
  have next := Order.succ_le_succ hj
  have row := selection_in_at p hi
  have col := lt_of_le_of_lt hj fit
  refine (dropped_at _ hi hj).eqTrans ((qsub_congr
    (mul_at (last_at A p first) (prefix_at A p hi next))
    (mul_at (last_at A p next) (prefix_at A p hi first))).eqTrans (Prf.eqSymm ?_))
  exact ipra_chain [minor_at _ _ _ _ _ _ _ hi hj row,
    recode_congr (cell_congr (.eqRefl _) (.eqRefl _) (tail_at hj)),
    recode_congr (scaled_column A (entry A m) (lt_of_lt_of_le row (le_succ_self _))
      (lt_of_lt_of_le col (le_succ_self _)) (PRA.succNeZero _)),
    recode_eq _ (qsub_canonical _ _)]

private theorem power_recode (q h : PTm n) :
    Γ ⊢[PRAAx] power (recode q) h ≐ power q h := by
  refine (product_congr_bounded (var 1) (recodeBody (var 1)) h (recode q) q ?_).eqTrans
    (product_recode (var 1) h q)
  ipra_enter [hi] using [subst_recode]
  exact .eqRefl _

theorem dropped_minor (A : PTm n) (p : Γ ⊢[PRAAx] selectionIn P h m)
    (fit : Γ ⊢[PRAAx] lt h m) :
    Γ ⊢[PRAAx] qmul (power (cell A m zero) h)
      (scalarDet (minorTable A (selector P h (succ h) m) (initialRows (succ h))
        (succ m) (succ h)) (succ h)) ≐
      qmul (qmul (unitSign h) (cell A m zero))
        (scalarDet (minorTable (eliminate A (entry A m) m) P (tailSelectors h) m h) h) := by
  have pivot := last_at A p (Order.lt_succ_of_le (zero_le h))
  have pow := (congrAp2 powerF (.eqRefl h) pivot).eqTrans (power_recode _ _)
  refine (qmul_congr pow.eqSymm (.eqRefl _)).eqTrans
    ((dropped_det (enlarged A P h m) h).eqTrans (qmul_congr
      ((qmul_congr (.eqRefl _) pivot).eqTrans (qmul_recode_right _ _)) ?_))
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual enlarged
  ipra_enter [hi,hj] with [p,fit] using [subst_valueEqual,subst_cell,subst_dropped,
    subst_minorTable,subst_selector,subst_initialRows,subst_selectionIn,subst_eliminate,
    subst_entry,subst_tailSelectors]
  exact value_equal_of_code (dropped_cell _ p fit hi hj)

#print axioms subst_tailSelectors
#print axioms tail_at
#print axioms tail_in
#print axioms dropped_minor

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
