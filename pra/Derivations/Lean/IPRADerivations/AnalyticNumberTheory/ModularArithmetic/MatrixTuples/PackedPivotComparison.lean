import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCandidateLinear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftFibers

/-! # Comparing affine and linear trials by subtracting a solution

Only the second component needs an offset. The pivot permutation acts
on the entire candidate, so the free upper block and the coefficients
of the lower block need no separate reindexings. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (translates subst_identifies)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t j X y w i a : PTm n} {A V W C R : PTm 2}

theorem trial_test (A V C : PTm 2) (p m d t X i j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (trial false A V C) i (trials p m d t X j y) ≐
      eqb (left p m t d X (inst2 A i (pairT j y)) (inst2 V i (pairT j y)))
        (inst2 C i (pairT j y)) :=
  trial_at false A V C p m d t X i (pairT j y)

theorem trial_solved (hit : Γ ⊢[PRAAx] neg (inst2 (trial false A W C) a (trials p m d t X j y) ≐ zero)) :
    Γ ⊢[PRAAx] left p m t d X (inst2 A a (pairT j y)) (inst2 W a (pairT j y)) ≐
      inst2 C a (pairT j y) :=
  eq_of_eqb_ne (.impI (hit.wk.impE ((trial_test _ _ _ _ _ _ _ _ _ _ _).eqTrans .hyp0)))

theorem pivot_trial (hp : Γ ⊢[PRAAx] le one p)
    (hs : Γ ⊢[PRAAx] sections W C R p m d t (pw p d) j y w)
    (hA : Γ ⊢[PRAAx] affine A A p m d m j y)
    (hV : Γ ⊢[PRAAx] affine V W p m d t j y)
    (hC : Γ ⊢[PRAAx] affine C C p m d m j y)
    (ha : Γ ⊢[PRAAx] lt a (candidates p m d j)) (hi : Γ ⊢[PRAAx] lt i (candidates p m d j))
    (hit : Γ ⊢[PRAAx] neg (inst2 (trial false A W C) a (trials p m d t X j y) ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (trial false A W C) i (trials p m d t X j y) ≐
      inst2 (trial false A V C) (inst2 subtract i (pivotData p m d j X a)) (trials p m d t X j y) := by
  have hc := (sections_at hs (translate_lt (m := m) (j := j) (i := i) a hp)).andE₁
  refine (trial_test _ _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((congrInst2 _ (subtract_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (trial_test _ _ _ _ _ _ _ _ _ _ _)).eqSymm)
  exact translate_equation X hp hc (affine_difference hp hA hi ha)
    (affine_difference hp hV hi ha) (affine_difference hp hC hi ha) (trial_solved hit)

theorem pivot_translates (X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hs : Γ ⊢[PRAAx] sections W C R p m d t (pw p d) j y w)
    (hA : Γ ⊢[PRAAx] affine A A p m d m j y)
    (hV : Γ ⊢[PRAAx] affine V W p m d t j y)
    (hC : Γ ⊢[PRAAx] affine C C p m d m j y) :
    Γ ⊢[PRAAx] translates (trial false A W C) (trial false A V C) subtract restore
      (candidates p m d j) (trials p m d t X j y) (trials p m d t X j y)
      (pairT X (pairT j (shape p m d))) := by
  unfold translates
  ipra_enter [ha,hit] with [hp,hs,hA,hV,hC] using
    [subst_identifies,subst_trials,subst_shape,subst_candidates,subst_sections,subst_affine,subst_inst2]
  refine .andI (pivot_permutation _ _ _ _ _ hp) ?_
  ipra_enter [hi] with [hp,hs,hA,hV,hC,ha,hit] using
    [subst_trials,subst_shape,subst_candidates,subst_sections,subst_affine,subst_inst2]
  exact pivot_trial hp hs hA hV hC ha hi hit

#print axioms pivot_translates

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
