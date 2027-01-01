import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtensionPadding
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingShiftedProduct

/-! # Pullback of a flag vector along a block extension

The adjoint reads the extended selector at each source ordinal. The
product calculation therefore supplies the same weight in every row. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (assignedDimensions subst_assignedDimensions byGroup subst_byGroup
  initialFilling subst_initialFilling columns subst_columns vector subst_vector vector_at
  adjoint_vector_at subst_value)
open GaussianFillingBlocks (tag groups subst_groups)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedMatrixAlgebra (matScale subst_matScale matScale_at)
open SpreadMatrixTrace (same row)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalFillingDiagramRows (decoded_valid)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M W B r s i : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D (M*W)) (he : Γ ⊢[PRAAx] fillingValid E (M*W))
    (fd : Γ ⊢[PRAAx] fits D (M*W)) (fe : Γ ⊢[PRAAx] fits E (M*W))
    (a : Γ ⊢[PRAAx] aligned D E M W B) (full : Γ ⊢[PRAAx] frontFull E r M W B)
    (src : Γ ⊢[PRAAx] assignedDimensions tag D (groups M r) (M*W) W)
    (tgt : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s)
    (cd : Γ ⊢[PRAAx] columns D (M*W) ≐ initialFilling D (M*W))
    (ce : Γ ⊢[PRAAx] columns E (M*W) ≐ initialFilling E (M*W))

include hd he fd fe a full src tgt h cd ce

private theorem pullback_at (X : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D (M*W))) :
    let d := M*W
    let m := retainedFillingCount E d
    let k := retainedFillingCount D d
    let Y := byGroup tag (padInputs X r M) d W
    let Z := vector D (byGroup tag X d W) d
    Γ ⊢[PRAAx] cell (rightMap (adjoint (embedding D E M W B) m k) (vector E Y d) k m one) i zero ≐
      cell (matScale (weight X r M W B) Z k one) i zero := by
  intro d m k Y Z
  have left := adjoint_vector_at Y he hi (embedded_at hd fe a hi).andE₁
  have right := vector_at D (byGroup tag X d W) d hi
  ipra_rw [embedded_entry E B hi,ce] at left using [subst_value]
  ipra_rw [cd] at right using [subst_value]
  exact ipra_chain [left,
    shifted_value (decoded_valid D d i hd) fd a full src tgt h (pad_corners X r M W),
    qmul_congr (.eqRefl _) right.eqSymm,← matScale_at _ _ _ _ _ _ hi (le_refl one)]

theorem pullback (X : PTm n) :
    let d := M*W
    let m := retainedFillingCount E d
    let k := retainedFillingCount D d
    let Y := byGroup tag (padInputs X r M) d W
    let Z := vector D (byGroup tag X d W) d
    Γ ⊢[PRAAx] same (rightMap (adjoint (embedding D E M W B) m k) (vector E Y d) k m one)
      (matScale (weight X r M W B) Z k one) k one := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hd,he,fd,fe,a,full,src,tgt,h,cd,ce] using
    [subst_fillingValid,subst_fits,subst_aligned,subst_frontFull,subst_assignedDimensions,
      subst_groups,subst_columns,subst_initialFilling,subst_cell,subst_rightMap,subst_adjoint,
      subst_embedding,subst_retainedFillingCount,subst_vector,subst_byGroup,subst_padInputs,
      subst_matScale,subst_weight]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact pullback_at hd he fd fe a full src tgt h cd ce _ hi

#print axioms pullback_at
#print axioms pullback

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
