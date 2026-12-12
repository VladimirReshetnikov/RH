import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedProjection

/-! The Gram matrix of the full translate is the sum of the Gram
matrices of the retained rows and the orthogonal residual. The
residual lives in the original coordinates, even when R has fewer
rows. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same read chain pre post flip assoc reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadInducedAction (coisometry projection)
open SpreadMatrixCompression (expansion)
open SpreadProjectionPairing (orthogonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem orthogonal_split (G Y A M d : PTm n)
    (retained : Γ ⊢[PRAAx] same G (rightMap (adjoint Y M d) A d M d) d d)
    (orth : Γ ⊢[PRAAx] same (gram A M d) (rightMap (adjoint A M d) Y d M d) d d) :
    Γ ⊢[PRAAx] split G (gram (residual Y A M d) M d) (gram Y M d) d := by
  unfold split
  ipra_enter [hi] with [retained,orth] using
    [subst_same,subst_rightMap,subst_adjoint,subst_gram,subst_residual]
  unfold splitRow
  ipra_enter [hj] with [hi,retained,orth] using
    [subst_same,subst_rightMap,subst_adjoint,subst_gram,subst_residual]
  exact cancel_mixed (read retained hi hj) (read orth hi hj)
    (right_column _ _ _ _ _ _ _ hi hj) (right_column _ _ _ _ _ _ _ hi hj)
    (left_column _ _ _ _ _ _ _ hi hj)

theorem orthogonal_columns (P Y M d : PTm n) (hp : Γ ⊢[PRAAx] orthogonal P M) :
    let A := rightMap P Y M M d
    Γ ⊢[PRAAx] same (gram A M d) (rightMap (adjoint A M d) Y d M d) d d := by
  intro A
  let Z := adjoint Y M d
  have left := chain (reverse_product P Y M M d) (pre Z d hp.andE₁)
  have fixed := chain (flip (assoc P P Y M M M d)) (post Y d hp.andE₂)
  have expand := fun X => chain (post X d left) (assoc Z P X d M M d)
  exact chain (expand A) (chain (pre Z d fixed) (flip (expand Y)))

def lost (R Y L M d : PTm n) := residual Y (rightMap (gram R L M) Y M M d) M d

ipra_subst lost

theorem pythagoras (R X Y L M d : PTm n)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (hx : Γ ⊢[PRAAx] same X (rightMap R Y L M d) L d) :
    Γ ⊢[PRAAx] split (gram X L d) (gram (lost R Y L M d) M d) (gram Y M d) d :=
  orthogonal_split _ _ _ _ _ (expansion R X Y L M d hx)
    (orthogonal_columns _ _ _ _ (projection R L M hr))

#print axioms pythagoras

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
