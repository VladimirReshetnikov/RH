import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtensionGram
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagProjection
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRegularSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScaledFixed

/-! # A block extension maps the grouped flag space into the larger one

The padded vector is the embedded vector times the determinant
weight. Cancel that weight only at nonsingular inputs, then pass to
the full flag space by polynomial cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (assignedDimensions subst_assignedDimensions byGroup subst_byGroup
  initialFilling subst_initialFilling columns subst_columns vector subst_vector vector_canonical
  determinantProduct subst_determinantProduct flagProjection subst_flagProjection labelled
  subst_labelled orbit_fixed regularImage regular_projection)
open GaussianFillingBlocks (tag groups subst_groups tag_covers)
open GaussianFixedColumns (carries)
open GaussianIsometryLift (lift_of_equal_gram)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matScale rightMap_scale_right rightMap_canonical matScale_one
  fixed_of_scale)
open SpreadMatrixTrace (same subst_same chain flip)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M W B r s : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D (M*W)) (he : Γ ⊢[PRAAx] fillingValid E (M*W))
    (fd : Γ ⊢[PRAAx] fits D (M*W)) (fe : Γ ⊢[PRAAx] fits E (M*W))
    (a : Γ ⊢[PRAAx] aligned D E M W B) (full : Γ ⊢[PRAAx] frontFull E r M W B)
    (src : Γ ⊢[PRAAx] assignedDimensions tag D (groups M r) (M*W) W)
    (tgt : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s)
    (cd : Γ ⊢[PRAAx] columns D (M*W) ≐ initialFilling D (M*W))
    (ce : Γ ⊢[PRAAx] columns E (M*W) ≐ initialFilling E (M*W))

include hd he fd fe a full src tgt h cd ce

theorem extension_lift (X : PTm n) :
    let d := M*W
    let m := retainedFillingCount E d
    let k := retainedFillingCount D d
    let V := vector D (byGroup tag X d W) d
    let Y := vector E (byGroup tag (padInputs X r M) d W) d
    Γ ⊢[PRAAx] same (matScale (weight X r M W B)
      (rightMap (embedding D E M W B) V m k one) m one) Y m one := by
  have lift := lift_of_equal_gram (embedding_gram hd he fe a)
    (extension_gram X hd he fd a full src tgt h cd ce)
    (pullback hd he fd fe a full src tgt h cd ce X) (vector_canonical _ _ _)
  exact chain (flip (rightMap_scale_right _ _ _ _ _ _)) lift

theorem regular_fixed {X : PTm n}
    (nz : Γ ⊢[PRAAx] neg (determinantProduct (groups M r) X M ≐ qzero)) :
    let d := M*W
    let m := retainedFillingCount E d
    let k := retainedFillingCount D d
    let Q := flagProjection (labelled tag E (groups M s) d M W) d
    let V := rightMap (embedding D E M W B) (vector D (byGroup tag X d W) d) m k one
    Γ ⊢[PRAAx] same (rightMap Q V m m one) V m one := by
  have eq := extension_lift hd he fd fe a full src tgt h cd ce X
  have fixed := orbit_fixed (padInputs X r M) he (tag_covers _ _) tgt
  exact fixed_of_scale (chain eq (flip (matScale_one _ _ _ (vector_canonical _ _ _))))
    fixed (weight_canonical _ _ _ _ _) (weight_nonzero_of_product W B nz) (rightMap_canonical _ _ _ _ _)

theorem extension_carries :
    let d := M*W
    let m := retainedFillingCount E d
    let k := retainedFillingCount D d
    let P := flagProjection (labelled tag D (groups M r) d M W) d
    let Q := flagProjection (labelled tag E (groups M s) d M W) d
    Γ ⊢[PRAAx] carries (embedding D E M W B) P Q m k := by
  refine regular_projection hd (tag_covers M W) src ?_
  dsimp only [regularImage]
  ipra_enter [nz] with [hd,he,fd,fe,a,full,src,tgt,h,cd,ce] using
    [subst_fillingValid,subst_fits,subst_aligned,subst_frontFull,subst_assignedDimensions,
      subst_groups,subst_columns,subst_initialFilling,subst_determinantProduct,subst_qzero,
      subst_same,subst_rightMap,subst_embedding,subst_retainedFillingCount,subst_vector,
      subst_byGroup,subst_flagProjection,subst_labelled]
  exact regular_fixed hd he fd fe a full src tgt h cd ce nz

#print axioms extension_lift
#print axioms regular_fixed
#print axioms extension_carries

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
