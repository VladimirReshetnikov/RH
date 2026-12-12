import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTwoLevelEstimate

/-! A common test for the two level primes. Only the sum of the
energies removed from the identity translate enters the action
estimate. Each prime can use its own way of paying for its share. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_congr subst_positive)
open GaussianRationalRightMapRank (rightMap)
open SpreadInducedRequest (estimates)
open SpreadMatrixTrace (same)
open SpreadGramError (approximation cost_sum deviation joint_loss lost removed separate
  subst_deviation trace_of_approximation)
open SpreadMatrixCompression (energy subst_energy)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram)
open SpreadInducedAction (coisometry)
open SpreadTranslatedTable (translate)
open SpreadTranslatedMoment (budget subst_budget)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def share (X M d : PTm n) :=
  positive (qsub (naturalPoint (d*num 128)) (energy X M d))

def combined (P Q Y M d : PTm n) :=
  positive (qsub (naturalPoint (d*discarded))
    (qadd (energy (removed P Y M d) M d) (energy (removed Q Y M d) M d)))

theorem share_of_approximation {X B M d w h : PTm n}
    (e : Γ ⊢[PRAAx] w+(h+h) ≐ num 128)
    (a : Γ ⊢[PRAAx] approximation X B M d w h) : Γ ⊢[PRAAx] share X M d := by
  have t := separate (trace_of_approximation X B M d w h a)
  ipra_rw [e] at t using [subst_positive,subst_qsub,subst_naturalPoint]
  exact t

theorem Level.share_of_tests (s : Level n) (b d M X : PTm n)
    (tests : Γ ⊢[PRAAx] s.tests b d) (err : Γ ⊢[PRAAx] s.residual b d M X) :
    Γ ⊢[PRAAx] share X M d :=
  share_of_approximation (by ipra_ring) (s.paid b d M X tests err)

theorem combined_of_shares (P Q Y M d : PTm n)
    (left : Γ ⊢[PRAAx] share (removed P Y M d) M d)
    (right : Γ ⊢[PRAAx] share (removed Q Y M d) M d) :
    Γ ⊢[PRAAx] combined P Q Y M d := by
  have e : Γ ⊢[PRAAx] discarded ≐ num 128+num 128 := by
    unfold discarded SpreadInducedRequest.levelCost
    ipra_ring
  unfold combined
  ipra_rw [e] using [subst_positive,subst_qsub,subst_naturalPoint]
  exact cost_sum _ _ _ left right (.eqRefl _)

private theorem cancel (x y z : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub x y) (qsub y z) ≐ qsub x z := by ipra_gauss_eq

theorem combined_estimates (S : PTm 3) (P Q R G L M d y b : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 6) b)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q M)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (both : Γ ⊢[PRAAx] same (gram R L M) (rightMap P Q M M M) M M) :
    let Y := translate S M d zero y
    let A := accuracy b
    let h := halfError b
    let D := deviation (gram Y M d) d (A*A) (h+h)
    (Γ ⊢[PRAAx] combined P Q Y M d) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy D d d))) →
    (Γ ⊢[PRAAx] budget S G M d y A A L) →
    (Γ ⊢[PRAAx] le one h ⋏ estimates S R G L M d y A h discarded) := by
  intro Y A h D total small ref
  have scale := reserve b hb
  have drop := positive_congr (cancel _ _ _)
    (positive_add _ _ total (joint_loss P Q R Y L M d hp hq hr both))
  refine .andI scale.andE₁ ?_
  dsimp only [estimates]
  have eq : Γ ⊢[PRAAx] h+h+discarded ≐ A := scale.andE₂
  ipra_rw [eq] using [subst_positive,subst_qsub,subst_energy,subst_deviation,subst_budget]
  exact .andI small (.andI drop ref)

#print axioms Level.share_of_tests
#print axioms combined_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale
