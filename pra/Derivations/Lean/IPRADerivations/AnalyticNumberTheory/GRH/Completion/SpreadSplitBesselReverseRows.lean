import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAmplitudeInverse

/-! Use the inverse orientation on the full table. A right
product of the inverse amplitudes gives the required left
product on taking adjoints. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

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

def atInverse (A : PTm 2) : PTm 2 :=
  inst2 A (inst2 inverseIndex (var 0) (fstT (var 1))) (sndT (var 1))

theorem at_inverse (A : PTm 2) (g z a : PTm n) :
    Γ ⊢[PRAAx] inst2 (atInverse A) g (pairT z a) ≐ inst2 A (inst2 inverseIndex g z) a := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT z a] (atInverse A) ≐ _
  simp only [atInverse,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 A (congrInst2 inverseIndex (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

def rightRows (f loc H A : PTm 2) (V G d u h a i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let L := Syn.shift d
    let r := inst2 f (inst2 loc (Syn.shift i) (Syn.shift u)) (pairT (var 0) (Syn.shift u))
    same (inst2 H r (Syn.shift h))
      (rightMap (inst2 A (var 0) (Syn.shift a)) (adjoint (Syn.shift V) L L) L L L) L L)

ipra_subst rightRows [Syn.subst_shift,Syn.shift_subst]

theorem right_rows_at {f loc H A : PTm 2} {V G d u h a i g : PTm n}
    (c : Γ ⊢[PRAAx] rightRows f loc H A V G d u h a i) (hg : Γ ⊢[PRAAx] lt g G) :
    let r := inst2 f (inst2 loc i u) (pairT g u)
    Γ ⊢[PRAAx] same (inst2 H r h) (rightMap (inst2 A g a) (adjoint V d d) d d d) d d := by
  dsimp only
  ipra_elim c at g with [hg] using [rightRows,subst_same,subst_rightMap,subst_adjoint]

theorem reverse_cell (H : PTm 2) (A V d r h : PTm n)
    (eq : Γ ⊢[PRAAx] same (inst2 H r h) (rightMap A (adjoint V d d) d d d) d d) :
    Γ ⊢[PRAAx] same (inst2 (stars H) r (pairT d h)) (rightMap V (adjoint A d d) d d d) d d := by
  ipra_rw [stars_at H r d h] using [subst_same]
  exact chain (star eq) (chain (reverse_product _ _ _ _ _) (double_product _ _ _ _ _))

theorem reverse_bessel (f loc H U : PTm 2) (V G d u h z i : PTm n)
    (c : Γ ⊢[PRAAx] rightRows f loc H (stars U) V G d u h (pairT d z) i) :
    Γ ⊢[PRAAx] leftRows f loc (stars H) U V G d u (pairT d h) z i := by
  unfold leftRows
  ipra_enter [hg] with [c] using [subst_same,subst_rightMap,subst_rightRows]
  have e := right_rows_at c hg
  refine chain (reverse_cell H _ _ _ _ _ e) ?_
  ipra_rw [stars_at U] using [subst_same,subst_rightMap,subst_adjoint]
  exact SpreadNeighborPullAdjoint.absorb _ _ _ _ _

#print axioms reverse_cell
#print axioms reverse_bessel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
