import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelUpdate

/-! # The flag projection fixes the orbit of the initial columns

The projection fixes every sample at the independent matrix labels.
In particular it fixes the vector at any specified family of matrices.
Multiplying by a grouped action just changes the assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row subst_same chain pre flip)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y : PTm n} {g : PTm 2}

theorem labelled_fixed (w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount L d
    Γ ⊢[PRAAx] same (rightMap (flagProjection L d) (samples L w d) r r one) (samples L w d) r one := by
  intro L r
  have e := labelled_in_span w hd c h
  exact chain (pre _ _ e) (chain (flag_fixes L d _ one) (flip e))

theorem labelled_orbit (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    Γ ⊢[PRAAx] same (samples L (labelValues E W M) d) (vector D (byGroup g W d y) d)
      (retainedFillingCount D d) one := by
  dsimp only
  unfold same row
  ipra_enter [hi,hj] with [hd,c,h] using [subst_covers,subst_assignedDimensions,subst_fillingValid,
    subst_cell,subst_samples,subst_labelled,subst_labelValues,subst_vector,subst_byGroup,
    subst_retainedFillingCount]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact labelled_samples _ hd c h hi

theorem orbit_fixed (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let r := retainedFillingCount D d
    let P := flagProjection (labelled g D E d M y) d
    let V := vector D (byGroup g W d y) d
    Γ ⊢[PRAAx] same (rightMap P V r r one) V r one := by
  intro r P V
  have fixed := labelled_fixed (labelValues E W M) hd c h
  ipra_rw [labelled_count g D E d M y] at fixed using [subst_same,subst_rightMap]
  have e := labelled_orbit W hd c h
  exact chain (pre _ _ (flip e)) (chain fixed e)

theorem labelled_action (A w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount L d
    let U := operator L (byGroup g A d y) d
    Γ ⊢[PRAAx] same (rightMap U (samples L w d) r r one)
      (samples L (updateLabels E A w M) d) r one := by
  dsimp only
  unfold same row
  ipra_enter [hi,hj] with [hd,c,h] using [subst_covers,subst_assignedDimensions,subst_fillingValid,
    subst_cell,subst_samples,subst_labelled,subst_updateLabels,subst_operator,subst_byGroup,
    subst_retainedFillingCount,subst_rightMap]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  have orig := lt_congr (.eqRefl _) (labelled_count g _ _ _ _ _) hi
  exact (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans (labelled_samples_update _ _ hd c h orig)

#print axioms labelled_fixed
#print axioms labelled_orbit
#print axioms orbit_fixed
#print axioms labelled_action

end LeanProofs.IPRA.Analysis.GaussianFillingAction
