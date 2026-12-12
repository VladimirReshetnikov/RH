import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselClassUnit

/-! Both right products use the same target class for each
column. Each Gram test uses the class in the reverse direction.
All three sums have length L instead of the source dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def classAction (f loc V H W A U P Q : PTm 2) (J G C L u h w a z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let R := inst2 V (var 0) (Syn.shift u)
    let x := pairT (var 0) (Syn.shift u)
    let b := Syn.shift C
    let l := Syn.shift L
    classUnit Q R b l x ⋏ classColumns P (adjoint R (b*l) (b*l)) b l x ⋏
    classRows f loc H A P R (Syn.shift G) b l (Syn.shift u) (Syn.shift h) (Syn.shift a) (var 0) ⋏
    classRows f loc W U P R (Syn.shift G) b l (Syn.shift u) (Syn.shift w) (Syn.shift z) (var 0))

ipra_subst classAction [Syn.subst_shift,Syn.shift_subst]

theorem class_action {f loc V H W A U P Q : PTm 2} {J G C L u h w a z : PTm n}
    (c : Γ ⊢[PRAAx] classAction f loc V H W A U P Q J G C L u h w a z) :
    Γ ⊢[PRAAx] rightAction f loc V H W A U J G (C*L) u h w a z := by
  unfold rightAction
  ipra_enter [hi] with [c] using [subst_classAction,subst_isometry,subst_rightRows]
  ipra_specialize c at (var 0) as r with [hi] using [classAction,subst_classUnit,subst_classColumns,
    subst_adjoint,subst_classRows]
  ipra_rcases r as ⟨t,s,e,b⟩
  exact .andI (class_isometry t) (.andI (class_rows _ _ _ _ _ _ _ _ _ _ _ _ _ s e)
    (class_rows _ _ _ _ _ _ _ _ _ _ _ _ _ s b))

#print axioms class_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
