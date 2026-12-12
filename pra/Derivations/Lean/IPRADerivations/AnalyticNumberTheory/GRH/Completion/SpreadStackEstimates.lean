import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadStackProjector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorGreedy

/-! Use the pivot frame from the selected stack at every history.
The only local estimates left are the lower bound on the projected
mass of one translate and the covariance of the translated columns. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadStackProjector

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadGramCovariance (covariance)
open SpreadGreedyStack (target domain score rankBody subst_target subst_domain)
open SpreadGreedySequence (history)
open SpreadProjectorGram (estimates near)

variable {n : ℕ} {Γ : List (Fm PTm n)} (X : Coordinates) (T : PTm 3) (B p inv : PTm 2)

def localTests (E v d A H c y : PTm n) :=
  let r := inst2 (rankBody T) c y
  let g := succ (fstT y)
  let x := pairT c y
  lt ((E+one)*r) (E*v) ⟶
    near (coefficients T) X (score T) v g d A H (inst2 (scale T) c y) x ⋏
    covariance X B p inv g d v x y

def tests (K E v d A H y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ localTests X T B p inv (Syn.shift E) (Syn.shift v)
    (Syn.shift d) (Syn.shift A) (Syn.shift H)
    (history (score T) (var 0) (Syn.shift y)) (Syn.shift y))

theorem estimates_of_tests (K E v d s A H y : PTm n)
    (hv : Γ ⊢[PRAAx] target y ≐ v) (hs : Γ ⊢[PRAAx] domain y ≐ s)
    (hV : Γ ⊢[PRAAx] le one v)
    (h : Γ ⊢[PRAAx] tests X T B p inv K E v d A H y) :
    Γ ⊢[PRAAx] estimates (coefficients T) X (scale T) T B p inv K E v d A H y := by
  unfold estimates
  ipra_enter [hi] with [hv,hs,hV] using [subst_target,subst_domain]
  have bounds := paid T (history (score T) (var 0) (Syn.shift y)) _ _
    (succ (fstT (Syn.shift y))*Syn.shift d) _ hv hs hV
  have obs := h.allOpen.wk.impE hi
  exact .impI (.andI bounds.andE₁.wk (.andI bounds.andE₂.wk (obs.wk.impE Prf.hyp0)))

#print axioms estimates_of_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadStackProjector
