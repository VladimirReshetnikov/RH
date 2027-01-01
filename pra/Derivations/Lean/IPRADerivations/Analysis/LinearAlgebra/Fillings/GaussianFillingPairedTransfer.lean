import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoordinateCount
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelCorrespondence
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelTransfer
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnTransfer

/-! # Transport between consecutive and paired variable names

In the source, paired coefficients are integer combinations of the
consecutively labelled ones. In the target, the reverse substitution
puts the image of the old projection in the paired span. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingBlocks (groups groups_dimensions)
open GaussianIntegerCells (integerRect)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRowElimination (subst_shape)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same)
open TerminalFillingDiagramRows (same_shape_at)
open TerminalFillingProductAction (fillingValid retainedFillingCount sameColumnShape
  subst_sameColumnShape subst_dimension subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {A B D d M R y X k : PTm n}

theorem common_shape (a : Γ ⊢[PRAAx] sameColumnShape A D d)
    (b : Γ ⊢[PRAAx] sameColumnShape B D d) : Γ ⊢[PRAAx] sameColumnShape A B d := by
  unfold sameColumnShape
  ipra_enter [hi] with [a,b] using [subst_sameColumnShape,subst_dimension,subst_height,subst_entry]
  have u := same_shape_at _ _ _ _ a hi
  have v := same_shape_at _ _ _ _ b hi
  exact .andI (u.andE₁.eqTrans v.andE₁.eqSymm) (u.andE₂.eqTrans v.andE₂.eqSymm)

theorem paired_integer_image (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y)
    (x : let F := labelled g D (groups M R) d M y
      let s := succ (flagDegree F d)
      Γ ⊢[PRAAx] integerRect (rightMap X (flagTable F d) k (retainedFillingCount D d) s) k s) :
    let P := paired g D d R y
    let r := succ (flagDegree P d)
    Γ ⊢[PRAAx] integerRect (rightMap X (flagTable P d) k (retainedFillingCount D d) r) k r := by
  have b := dimensions_of_assignment (groups_dimensions M R) c a
  have e := flag_relabel (paired_valid g R y hd) (labelled_valid g (groups M R) M y hd)
    (common_shape (paired_shape g _ _ _ _) (labelled_shape g _ _ _ _ _))
    ((paired_columns g _ _ _ _).eqTrans (labelled_columns g _ _ _ _ _).eqSymm)
    (pairedFromFlat_map c a) (paired_bounds c b) (labelled_bounds c a)
  dsimp only at e
  ipra_rw [paired_count g D d R y] at e using [subst_same,subst_rightMap]
  exact GaussianColumnTransfer.integer_image e (labelTransfer_integer _ _ _ _ _) x

theorem paired_fixed_image (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y)
    (x : let m := retainedFillingCount D d
      let F := labelled g D (groups M R) d M y
      Γ ⊢[PRAAx] same (rightMap (flagProjection F d) X m m k) X m k) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] same (rightMap (flagProjection (paired g D d R y) d) X m m k) X m k := by
  have b := dimensions_of_assignment (groups_dimensions M R) c a
  have e := flag_relabel (labelled_valid g (groups M R) M y hd) (paired_valid g R y hd)
    (common_shape (labelled_shape g _ _ _ _ _) (paired_shape g _ _ _ _))
    ((labelled_columns g _ _ _ _ _).eqTrans (paired_columns g _ _ _ _).eqSymm)
    (flatFromPaired_map c a) (labelled_bounds c a) (paired_bounds c b)
  have p := flag_shape (Γ := Γ) (paired g D d R y) d
  dsimp only at e
  ipra_rw [labelled_count g D (groups M R) d M y] at e using [subst_same,subst_rightMap]
  ipra_rw [paired_count g D d R y] at p using [subst_shape]
  dsimp only [flagProjection] at x ⊢
  ipra_rw [labelled_count g D (groups M R) d M y] at x using [subst_same,subst_rightMap,SpreadProjectorSize.subst_onto]
  ipra_rw [paired_count g D d R y] using [subst_same,subst_rightMap,SpreadProjectorSize.subst_onto]
  exact GaussianColumnTransfer.fixed_image e p x

#print axioms common_shape
#print axioms paired_integer_image
#print axioms paired_fixed_image

end LeanProofs.IPRA.Analysis.GaussianFillingAction
