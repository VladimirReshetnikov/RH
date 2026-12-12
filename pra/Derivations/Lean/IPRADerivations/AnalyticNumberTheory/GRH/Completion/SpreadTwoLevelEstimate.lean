import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSingleLevel

/-! Combine the two level estimates at the same absolute scale.
The full moment and identity Gram test now both use the original
translate scale A, without an undetermined loss parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalRightMapRank (rightMap)
open SpreadInducedRequest (estimates of_levels)
open SpreadMatrixTrace (same)
open SpreadGramError (deviation subst_deviation removed)
open SpreadMatrixCompression (energy subst_energy)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram)
open SpreadInducedAction (coisometry)
open SpreadTranslatedTable (translate)
open SpreadTranslatedMoment (budget subst_budget)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem adjust (S : PTm 3) (G L M d y A H C t : PTm n)
    (e : Γ ⊢[PRAAx] H ≐ A)
    (small : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy (deviation C d (A*A) t) d d)))
    (ref : Γ ⊢[PRAAx] budget S G M d y A A L) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy (deviation C d (A*H) t) d d)) ⋏
      budget S G M d y A H L := by
  ipra_rw [e] using [subst_positive,subst_qsub,subst_energy,subst_deviation,subst_budget]
  exact .andI small ref

theorem original (S : PTm 3) (left right : Level n) (P Q R G L M d y b : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 6) b)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q M)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (both : Γ ⊢[PRAAx] same (gram R L M) (rightMap P Q M M M) M M)
    (lc : Γ ⊢[PRAAx] left.tests b d) (rc : Γ ⊢[PRAAx] right.tests b d) :
    let Y := translate S M d zero y
    let A := accuracy b
    let h := halfError b
    let D := deviation (gram Y M d) d (A*A) (h+h)
    (Γ ⊢[PRAAx] left.residual b d M (removed P Y M d)) →
    (Γ ⊢[PRAAx] right.residual b d M (removed Q Y M d)) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy D d d))) →
    (Γ ⊢[PRAAx] budget S G M d y A A L) →
    (Γ ⊢[PRAAx] le one h ⋏ estimates S R G L M d y A h discarded) := by
  intro Y A h D lp rp small ref
  have scale := reserve b hb
  have paid := adjust S G L M d y A _ (gram Y M d) (h+h) scale.andE₂ small ref
  exact .andI scale.andE₁ (of_levels S P Q R (left.principal b d) (right.principal b d)
    G L M d y A h (num 64) (num 64) (num 32) (num 32) hp hq hr both
    (left.paid b d M _ lc lp) (right.paid b d M _ rc rp) paid.andE₁ paid.andE₂)

#print axioms original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale
