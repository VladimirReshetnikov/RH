import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselReverseRows

/-! Right multiplication at the inverse suffices for both
amplitude families. Evaluate each full table in the inverse
orientation and apply the adjoint at readout. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_amplitude (f loc H D : PTm 2) (p N s M d Y y V u h i : PTm n)
    (hp : Γ ⊢[PRAAx] field p N)
    (rep : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y)
    (c : Γ ⊢[PRAAx] rightRows f loc H (atInverse (amplitude D)) V (survivors p N s) d u h
      (pairT (parameters p N s) (frameData Y M d y)) i) :
    Γ ⊢[PRAAx] leftRows f loc (stars H) (amplitude D) V (survivors p N s) d u (pairT d h)
      (frameData Y M d y) i := by
  unfold leftRows
  ipra_enter [hg] with [hp,rep,c] using [subst_same,subst_rightMap,subst_field,subst_survivors,
    subst_unitary,subst_parameters,subst_frameData,subst_rightRows]
  have e := right_rows_at c hg
  refine chain (reverse_cell H _ _ _ _ _ e) ?_
  ipra_rw [at_inverse (amplitude D)] using [subst_same,subst_rightMap,subst_adjoint]
  exact pre _ _ (amplitude_inverse D _ _ _ _ _ _ _ _ hp rep hg)

def rightAction (f loc V H W A U : PTm 2) (J G d u h w a z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let R := inst2 V (var 0) (Syn.shift u)
    isometry R (Syn.shift d) ⋏
    rightRows f loc H A R (Syn.shift G) (Syn.shift d) (Syn.shift u) (Syn.shift h) (Syn.shift a) (var 0) ⋏
    rightRows f loc W U R (Syn.shift G) (Syn.shift d) (Syn.shift u) (Syn.shift w) (Syn.shift z) (var 0))

ipra_subst rightAction [Syn.subst_shift,Syn.shift_subst]

theorem right_action_at {f loc V H W A U : PTm 2} {J G d u h w a z i : PTm n}
    (c : Γ ⊢[PRAAx] rightAction f loc V H W A U J G d u h w a z) (hi : Γ ⊢[PRAAx] lt i J) :
    let R := inst2 V i u
    Γ ⊢[PRAAx] isometry R d ⋏ rightRows f loc H A R G d u h a i ⋏ rightRows f loc W U R G d u w z i := by
  dsimp only
  ipra_elim c at i with [hi] using [rightAction,subst_isometry,subst_rightRows]

theorem reverse_action (f loc V H W D U : PTm 2) (p N s M d Y y J u h w z : PTm n)
    (hp : Γ ⊢[PRAAx] field p N)
    (rep : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y)
    (c : Γ ⊢[PRAAx] rightAction f loc V H W (atInverse (amplitude D)) (stars U) J (survivors p N s)
      d u h w (pairT (parameters p N s) (frameData Y M d y)) (pairT d z)) :
    Γ ⊢[PRAAx] equivariant f loc V (stars H) (stars W) (amplitude D) U J (survivors p N s) d u
      (pairT d h) (pairT d w) (frameData Y M d y) z := by
  unfold equivariant
  ipra_enter [hi] with [hp,rep,c] using [subst_field,subst_survivors,subst_unitary,subst_parameters,
    subst_frameData,subst_isometry,subst_leftRows,subst_rightAction]
  have r := right_action_at c hi
  exact .andI r.andE₁ (.andI (reverse_amplitude f loc H D _ _ _ _ _ _ _ _ _ _ _ hp rep r.andE₂.andE₁)
    (reverse_bessel f loc W U _ _ _ _ _ _ _ r.andE₂.andE₂))

#print axioms reverse_amplitude
#print axioms reverse_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
