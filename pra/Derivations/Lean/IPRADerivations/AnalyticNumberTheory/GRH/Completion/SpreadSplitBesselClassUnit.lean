import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselClassColumns

/-! The very same short sums test isometry. Columns of V
select classes in one direction, columns of V* in the other.
A choice of an inverse matrix is unnecessary. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadSingular (field subst_field nonempty)
open SpreadMatrixTrace (same subst_same read chain flip pre post assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadInducedAction (identity_of_same same_self)
open GaussianRationalRightInverseRank (identityRow)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open GaussianRationalFiberVandermonde (delta_canonical)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalConjugation (point_zero point_congr)
open GaussianRationalFiniteSum (sum_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitTable (d : PTm n) := SpreadRestriction.select (var 0) d d zero
ipra_subst unitTable [SpreadRestriction.subst_select]

theorem unit_table (d : PTm n) : Γ ⊢[PRAAx] identityCells (unitTable d) d := by
  unfold identityCells identityRow
  ipra_enter [hi,hj] using [subst_cell,subst_unitTable,subst_recode,GaussianRationalFiberVandermonde.subst_delta]
  have e := SpreadRestriction.entry (var 0) _ _ zero _ _ hi hj
  simp only [inst2,Syn.subst_var,Matrix.cons_val_zero] at e
  exact (recode_congr e).eqTrans (recode_eq _ (delta_canonical _ _))

def classUnit (P : PTm 2) (V C L z : PTm n) :=
  let d := C*L
  classColumns P V C L z ⋏ columnTest P (unitTable d) (adjoint V d d) V C L z
ipra_subst classUnit

theorem class_isometry {P : PTm 2} {V C L z : PTm n}
    (h : Γ ⊢[PRAAx] classUnit P V C L z) :
    Γ ⊢[PRAAx] isometry V (C*L) :=
  identity_of_same (flip (class_product h.andE₁ h.andE₂)) (unit_table _)

def classRows (f loc H A P : PTm 2) (V G C L u h a i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let d := Syn.shift C * Syn.shift L
    let r := inst2 f (inst2 loc (Syn.shift i) (Syn.shift u)) (pairT (var 0) (Syn.shift u))
    columnTest P (inst2 H r (Syn.shift h)) (inst2 A (var 0) (Syn.shift a))
      (adjoint (Syn.shift V) d d) (Syn.shift C) (Syn.shift L) (pairT (Syn.shift i) (Syn.shift u)))

ipra_subst classRows [Syn.subst_shift,Syn.shift_subst]

theorem class_rows (f loc H A P : PTm 2) (V G C L u h a i : PTm n)
    (s : Γ ⊢[PRAAx] classColumns P (adjoint V (C*L) (C*L)) C L (pairT i u))
    (v : Γ ⊢[PRAAx] classRows f loc H A P V G C L u h a i) :
    Γ ⊢[PRAAx] rightRows f loc H A V G (C*L) u h a i := by
  unfold rightRows
  ipra_enter [hg] with [s,v] using [subst_rightMap,subst_adjoint,subst_same,subst_classRows,subst_classColumns]
  ipra_specialize v at (var 0) as e with [hg] using [classRows,subst_columnTest,subst_adjoint]
  exact class_product s e

#print axioms class_isometry
#print axioms class_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
