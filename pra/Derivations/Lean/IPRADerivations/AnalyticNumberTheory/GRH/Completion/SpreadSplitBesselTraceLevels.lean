import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTracePaid

/-! The two trace comparisons spend the same total allowance
as the two corrected Gram comparisons. The scale and the full
moment budget on the original translates are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 255000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient Level)
open SpreadClassPairing (character hermitian_star model_trace)
open SpreadGramError (approximation sub_congr centered subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint natural_point_add subst_naturalPoint)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_congr subst_positive)
open SpreadMatrixCompression (energy subst_energy)
open SpreadOrthogonalProjector (gram)
open GaussianRationalRightMapRank (rightMap)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry)
open SpreadMatrixTrace (same)
open SpreadGramError (deviation subst_deviation removed lost trace_of_approximation two_levels)
open SpreadSplit.Bessel (paid)
open SpreadInducedRequest (estimates)
open SpreadTranslatedTable (translate)
open SpreadTranslatedMoment (budget subst_budget)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_levels (P Q R Y B C L M d : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q M)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (both : Γ ⊢[PRAAx] same (gram R L M) (rightMap P Q M M M) M M)
    (left : Γ ⊢[PRAAx] paid (removed P Y M d) B M d)
    (right : Γ ⊢[PRAAx] paid (removed Q Y M d) C M d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*discarded)) (energy (SpreadGramError.lost R Y L M d) M d)) := by
  have cost := two_levels P Q R Y L M d _ _ _ _ (num 96) (num 96) (num 16) (num 16)
    hp hq hr both (trace_of_approximation _ _ _ _ _ _ left) (trace_of_approximation _ _ _ _ _ _ right)
  have eq : Γ ⊢[PRAAx] discarded ≐ (num 96+(num 16+num 16))+(num 96+(num 16+num 16)) := by
    unfold discarded SpreadInducedRequest.levelCost
    ipra_ring
  ipra_rw [eq] using [subst_positive,subst_qsub,subst_naturalPoint]
  exact cost

theorem trace_estimates (S : PTm 3) (P Q R B C G L M d y b : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 6) b)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q M)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (both : Γ ⊢[PRAAx] same (gram R L M) (rightMap P Q M M M) M M) :
    let Y := SpreadTranslatedTable.translate S M d zero y
    let A := accuracy b
    let h := halfError b
    let D := deviation (gram Y M d) d (A*A) (h+h)
    (Γ ⊢[PRAAx] paid (removed P Y M d) B M d) →
    (Γ ⊢[PRAAx] paid (removed Q Y M d) C M d) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy D d d))) →
    (Γ ⊢[PRAAx] budget S G M d y A A L) →
    (Γ ⊢[PRAAx] le one h ⋏ estimates S R G L M d y A h discarded) := by
  intro Y A h D left right small ref
  have scale := SpreadLevelScale.reserve b hb
  refine .andI scale.andE₁ ?_
  dsimp only [estimates]
  have eq : Γ ⊢[PRAAx] h+h+discarded ≐ A := scale.andE₂
  ipra_rw [eq] using [subst_positive,subst_qsub,subst_energy,subst_deviation,subst_budget]
  exact .andI small (.andI (trace_levels _ _ _ _ _ _ _ _ _ hp hq hr both left right) ref)

#print axioms trace_levels
#print axioms trace_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale
