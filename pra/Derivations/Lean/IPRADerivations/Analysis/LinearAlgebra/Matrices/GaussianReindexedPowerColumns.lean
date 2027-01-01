import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianRowSelector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianShiftedPowerColumns
import IPRADerivations.Core.BoundedSums

/-! # Reindexing a Gaussian polynomial coefficient matrix

Compare two power columns after reassigning the exponents of one of them.
The intermediate comparison uses enough columns for every exponent. On
returning to the original width the selector automatically drops exponents
outside it and combines all coefficients with equal exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.GaussianPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCell (isIntCell_congr)
open GaussianIntegerCells (integerRect integerRow isIntCell_delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalHorner (canonical subst_canonical subst_qzero)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalReciprocal (power subst_power power_canonical)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at)
open SpreadMatrixTrace (same subst_same row read assoc pre chain flip)
open SpreadRestriction (select subst_select select_at entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {x z B C m r s R i j : PTm n}

private def reindexedBody (f : PTm 2) : PTm 3 :=
  power (sndT (var 2)) (inst2 f (var 0) (fstT (var 2)))

def reindexedPowerColumn (f : PTm 2) (x z s : PTm n) :=
  table (reindexedBody f) s one (pairT x z)

ipra_subst reindexedPowerColumn [subst_table]

theorem reindexedPowerColumn_at (f : PTm 2) (x z : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] cell (reindexedPowerColumn f x z s) i zero ≐ power z (inst2 f i x) := by
  ipra_table hi (le_refl one) [reindexedBody,subst_power,subst_inst2]

def reindexedAction (f : PTm 2) (x B C m r s : PTm n) :=
  Fm.all (canonical (var 0) ⟶
    same (rightMap (Syn.shift B) (powerColumn (var 0) (Syn.shift r))
        (Syn.shift m) (Syn.shift r) one)
      (rightMap (Syn.shift C) (reindexedPowerColumn f (Syn.shift x) (var 0) (Syn.shift s))
        (Syn.shift m) (Syn.shift s) one) (Syn.shift m) one)

ipra_subst reindexedAction [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_same,
  subst_rightMap,subst_powerColumn,subst_reindexedPowerColumn]

theorem reindexedAction_at (h : Γ ⊢[PRAAx] reindexedAction f x B C m r s)
    (hc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] same (rightMap B (powerColumn z r) m r one)
      (rightMap C (reindexedPowerColumn f x z s) m s one) m one := by
  ipra_elim h at z with [hc] using [reindexedAction,subst_canonical,subst_same,
    subst_rightMap,subst_powerColumn,subst_reindexedPowerColumn]

theorem select_integer (f : PTm 2) (s r x : PTm n) :
    Γ ⊢[PRAAx] integerRect (select f s r x) s r := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_cell,subst_select]
  exact isIntCell_congr (entry _ _ _ _ _ _ hi hj).eqSymm (isIntCell_delta _ _)

theorem select_powers (z : PTm n) (h : Γ ⊢[PRAAx] lt (ap2 (sumF f) s x) R) :
    Γ ⊢[PRAAx] same (rightMap (select f s R x) (powerColumn z R) s R one)
      (reindexedPowerColumn f x z s) s one := by
  unfold same row
  ipra_enter [hi,hj] with [h] using [subst_ap2,subst_cell,subst_rightMap,
    subst_select,subst_powerColumn,subst_reindexedPowerColumn]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  have he := lt_of_le_of_lt (sum_term_le f hi) h
  exact ipra_chain [select_at _ _ _ _ _ _ _ _ hi (le_refl one) he,
    recode_congr (power_column_at _ _ _ he),recode_eq _ (power_canonical _ _),
    ← reindexedPowerColumn_at _ _ _ hi]

private theorem padded_reindex (h : Γ ⊢[PRAAx] reindexedAction f x B C m r s)
    (hr : Γ ⊢[PRAAx] le r R) (he : Γ ⊢[PRAAx] lt (ap2 (sumF f) s x) R) :
    Γ ⊢[PRAAx] same (rightMap B (window zero r R) m r R) (rightMap C (select f s R x) m s R) m R := by
  apply punctured_products
  ipra_enter [hc,_hz] with [h,hr,he] using [punctured,subst_reindexedAction,subst_canonical,
    subst_qzero,subst_ap2,subst_same,subst_rightMap,subst_window,subst_select,subst_powerColumn]
  exact ipra_chain chain with flip [padded_evaluation_zero _ _ _ hr,reindexedAction_at h hc,
    ← pre _ _ (select_powers _ he),← assoc _ _ _ _ _ _ _]

private theorem select_prefix (f : PTm 2) (x C s : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hR : Γ ⊢[PRAAx] lt j R) (hr : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (rightMap C (select f s R x) m s R) i j ≐
      cell (rightMap C (select f s r x) m s r) i j := by
  refine ipra_chain [right_map_cell _ _ _ _ _ _ _ hi hR,?_,← right_map_cell _ _ _ _ _ _ _ hi hr]
  ipra_qsum_congr [hk] with [hR,hr] using [scalarDot,subst_scalarData,subst_select]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _)
    ((entry f _ _ _ _ _ hk hR).eqTrans (entry f _ _ _ _ _ hk hr).eqSymm),← scalar_body_at _ _ _ _ _]

theorem reindexed_coefficients (hB : Γ ⊢[PRAAx] canonicalCells B m r)
    (h : Γ ⊢[PRAAx] reindexedAction f x B C m r s) :
    Γ ⊢[PRAAx] same B (rightMap C (select f s r x) m s r) m r := by
  have hr := le_add_right (Γ := Γ) r (succ (ap2 (sumF f) s x))
  have e := padded_reindex h hr (le_add_left _ _)
  unfold same row
  ipra_enter [hi,hj] with [hB,hr,e] using [subst_canonicalCells,subst_ap2,subst_same,subst_cell,
    subst_rightMap,subst_window,subst_select]
  have hj' := lt_of_lt_of_le hj hr
  exact ipra_chain [← recode_eq _ (canonical_at hB hi hj),
    ← window_coefficient _ (le_congr (zero_add _).eqSymm (.eqRefl _) hr) hi hj,
    cell_congr (.eqRefl _) (.eqRefl _) (zero_add _),read e hi hj',select_prefix _ _ _ _ hi hj' hj]

#print axioms subst_reindexedPowerColumn
#print axioms reindexedPowerColumn_at
#print axioms subst_reindexedAction
#print axioms reindexedAction_at
#print axioms select_integer
#print axioms select_powers
#print axioms padded_reindex
#print axioms select_prefix
#print axioms reindexed_coefficients

end LeanProofs.IPRA.Analysis.GaussianPowerColumn
