import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagInvariant
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionCommute

/-! # The flag projection commutes with the grouped matrix action

The adjoint is another grouped action. Thus both maps preserve
the range of the coefficient table. After proving commutation on
the labelled diagram, return to the original filling coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same row subst_same flip chain pre post right_map_code)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y : PTm n} {g : PTm 2}

theorem labelled_commute (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount L d
    let P := flagProjection L d
    let U := operator L (byGroup g A d y) d
    Γ ⊢[PRAAx] same (rightMap P U r r r) (rightMap U P r r r) r r := by
  intro L r P U
  refine GaussianProjectionCommute.commute (flag_shape L d) (flag_invariant A hd c h) ?_
  have e := grouped_adjoint A (labelled_valid g E M y hd) c (labelled_dimensions M h)
  ipra_rw [e] using [subst_same,subst_rightMap]
  exact flag_invariant _ hd c h

theorem labelled_same_operator (g : PTm 2) (D E d M y A : PTm n) :
    let r := retainedFillingCount D d
    Γ ⊢[PRAAx] same (operator (labelled g D E d M y) A d) (operator D A d) r r := by
  dsimp only
  unfold same row
  ipra_enter [hi,hj] using [subst_operator,subst_cell,subst_labelled,subst_retainedFillingCount]
  exact labelled_operator g _ _ _ _ hi hj

theorem flag_commute (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let r := retainedFillingCount D d
    let P := flagProjection (labelled g D E d M y) d
    let U := operator D (byGroup g A d y) d
    Γ ⊢[PRAAx] rightMap P U r r r ≐ rightMap U P r r r := by
  intro r P U
  have comm := labelled_commute A hd c h
  ipra_rw [labelled_count g D E d M y] at comm using [subst_same,subst_rightMap]
  have e := labelled_same_operator (Γ := Γ) g D E d M y (byGroup g A d y)
  exact right_map_code (chain (pre P r (flip e)) (chain comm (post P r e)))

#print axioms labelled_commute
#print axioms labelled_same_operator
#print axioms flag_commute

end LeanProofs.IPRA.Analysis.GaussianFillingAction
