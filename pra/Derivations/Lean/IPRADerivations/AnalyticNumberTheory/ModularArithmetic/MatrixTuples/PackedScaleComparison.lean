import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCandidateAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetSection

/-! # The cosets indexed by nonzero coefficients

When a nonzero coefficient acts by a unit, covariance of the three
matrix outputs gives a permutation identifying its block of trials
with the trials for the representative coset. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (firstBlock otherBlocks subst_identifies)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t j X y z a i : PTm n} {A V W C T D : PTm 2}

theorem trial_keeps (X : PTm n) (hA : Γ ⊢[PRAAx] keeps A p m d j y)
    (hV : Γ ⊢[PRAAx] keeps V p m d j y) (hC : Γ ⊢[PRAAx] keeps C p m d j y) :
    Γ ⊢[PRAAx] firstBlock (trial false A V C) (trial false A V C)
      (candidates p m d j) (trials p m d t X j y) (trials p m d t X (succ j) y) := by
  unfold firstBlock
  ipra_enter [hi] with [hA,hV,hC] using [subst_trials,subst_candidates,subst_keeps,subst_inst2]
  refine (trial_test _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (trial_test _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact Common.congrEqb (add_eq _ _ _ (keeps_at hA hi) (mul_eq _ _ _ _ (.eqRefl _) (keeps_at hV hi)))
    (keeps_at hC hi)

theorem scale_trial (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rightUnits T D p d z) (hb : Γ ⊢[PRAAx] boundedOutputs C p m d j y)
    (hA : Γ ⊢[PRAAx] covariant A A T p m d m j y z)
    (hV : Γ ⊢[PRAAx] covariant V W T p m d t j y z)
    (hC : Γ ⊢[PRAAx] covariant C C T p m d m j y z)
    (ha : Γ ⊢[PRAAx] le one a) (hs : Γ ⊢[PRAAx] lt a (pw p d))
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] inst2 (trial false A W C) i (trials p m d t X j y) ≐
      inst2 (offB (trial false A V C)) (inst2 (scaling T) i (scaleData p m d j X a z))
        (pairT (a * candidates p m d j) (trials p m d t X (succ j) y)) := by
  have e := scaling_at (Γ := Γ) T p m d j X a z i
  refine .eqSymm ((inst2_offB_pair _ _ _ _).eqTrans
    ((congrInst2 _ (congrAdd (.eqRefl _) e) (.eqRefl _)).eqTrans
      ((trial_test _ _ _ _ _ _ _ _ _ _ _).eqTrans
        (Prf.eqTrans ?_ (trial_test _ _ _ _ _ _ _ _ _ _ _).eqSymm))))
  exact scale_equation X hp (rightUnits_at h ha hs) (boundedOutputs_at hb hi)
    (covariant_at hA ha hs hi) (covariant_at hV ha hs hi) (covariant_at hC ha hs hi)

theorem scale_blocks (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rightUnits T D p d z) (hb : Γ ⊢[PRAAx] boundedOutputs C p m d j y)
    (hA : Γ ⊢[PRAAx] covariant A A T p m d m j y z)
    (hV : Γ ⊢[PRAAx] covariant V W T p m d t j y z)
    (hC : Γ ⊢[PRAAx] covariant C C T p m d m j y z) :
    Γ ⊢[PRAAx] otherBlocks (trial false A W C) (trial false A V C) (scaling T) (scaling D)
      (candidates p m d j) (pw p d) (trials p m d t X j y) (trials p m d t X (succ j) y)
      (pairT X (pairT j (scaleArgs p m d z))) := by
  unfold otherBlocks
  ipra_enter [ha,hs] with [hp,h,hb,hA,hV,hC] using [subst_identifies,subst_candidates,
    subst_trials,subst_scaleArgs,subst_rightUnits,subst_boundedOutputs,subst_covariant]
  refine .andI (scaling_permutation _ _ _ hp (rightUnits_at h ha hs)) ?_
  ipra_enter [hi] with [hp,h,hb,hA,hV,hC,ha,hs] using [subst_inst2,subst_candidates,
    subst_trials,subst_scaleArgs,subst_rightUnits,subst_boundedOutputs,subst_covariant]
  exact scale_trial _ hp h hb hA hV hC ha hs hi

#print axioms trial_keeps
#print axioms scale_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
