import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselColumnProduct

/-! A column of a translated Bessel matrix selects one target
class. Use the same class program for every amplitude and a
separate program in the opposite direction for the Gram test. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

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

def classColumns (P : PTm 2) (B C L z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C * Syn.shift L) ⟶
    let c := inst2 P (var 0) (Syn.shift z)
    lt c (Syn.shift C) ⋏ supported (Syn.shift B) (Syn.shift C) (Syn.shift L) (var 0) c)

def columnRow (P : PTm 2) (H A B C L z i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C * Syn.shift L) ⟶
    cell (Syn.shift H) (Syn.shift i) (var 0) ≐ stripDot (Syn.shift A) (Syn.shift B)
      (Syn.shift L) (Syn.shift i) (var 0) (inst2 P (var 0) (Syn.shift z)))

def columnTest (P : PTm 2) (H A B C L z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C * Syn.shift L) ⟶
    columnRow P (Syn.shift H) (Syn.shift A) (Syn.shift B) (Syn.shift C) (Syn.shift L)
      (Syn.shift z) (var 0))

ipra_subst columnRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst classColumns [Syn.subst_shift,Syn.shift_subst]
ipra_subst columnTest [Syn.subst_shift,Syn.shift_subst]

theorem class_at {P : PTm 2} {B C L z j : PTm n}
    (h : Γ ⊢[PRAAx] classColumns P B C L z) (hj : Γ ⊢[PRAAx] lt j (C*L)) :
    Γ ⊢[PRAAx] lt (inst2 P j z) C ⋏ supported B C L j (inst2 P j z) := by
  ipra_elim h at j with [hj] using [classColumns,subst_supported]

theorem class_product {P : PTm 2} {H A B C L z : PTm n}
    (h : Γ ⊢[PRAAx] classColumns P B C L z)
    (v : Γ ⊢[PRAAx] columnTest P H A B C L z) :
    Γ ⊢[PRAAx] same H (rightMap A B (C*L) (C*L) (C*L)) (C*L) (C*L) := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,v] using [subst_classColumns,subst_columnTest,subst_cell,subst_rightMap]
  have r := class_at h hj
  ipra_specialize v at (var 1) as t with [hi] using [columnTest,subst_columnRow]
  ipra_specialize t at (var 0) as e with [hj] using [columnRow,subst_stripDot,subst_cell]
  exact e.eqTrans (short_product _ _ _ _ _ _ _ _ _ r.andE₂ r.andE₁ hi hj).eqSymm

#print axioms class_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
