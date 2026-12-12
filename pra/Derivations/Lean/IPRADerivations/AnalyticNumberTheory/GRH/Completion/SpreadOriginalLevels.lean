import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCenteredTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadOriginalMoments

/-! Supply the discarded-energy term of the full action comparison
from two separate approximations at the identity translate. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedRequest

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive)
open SpreadMatrixTrace (same)
open SpreadMatrixCompression (energy)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry)
open SpreadGramError (deviation removed approximation trace_of_approximation two_levels)
open SpreadOrthogonalProjector (gram)
open SpreadTranslatedTable (translate)
open SpreadTranslatedMoment (budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def levelCost (u v h k : PTm n) := (u+(h+h))+(v+(k+k))

ipra_subst levelCost

theorem of_levels (S : PTm 3) (P Q R B C G L M d y A a u v h k : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q M)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (both : Γ ⊢[PRAAx] same (gram R L M) (rightMap P Q M M M) M M) :
    let Y := translate S M d zero y
    let w := levelCost u v h k
    let H := a+a+w
    let D := deviation (gram Y M d) d (A*H) (a+a)
    (Γ ⊢[PRAAx] approximation (removed P Y M d) B M d u h) →
    (Γ ⊢[PRAAx] approximation (removed Q Y M d) C M d v k) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy D d d))) →
    (Γ ⊢[PRAAx] budget S G M d y A H L) →
    (Γ ⊢[PRAAx] estimates S R G L M d y A a w) := by
  intro Y w H D left right small ref
  have p := trace_of_approximation _ _ _ _ _ _ left
  have q := trace_of_approximation _ _ _ _ _ _ right
  exact .andI small (.andI (two_levels P Q R Y L M d _ _ _ _ u v h k hp hq hr both p q) ref)

#print axioms of_levels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedRequest
