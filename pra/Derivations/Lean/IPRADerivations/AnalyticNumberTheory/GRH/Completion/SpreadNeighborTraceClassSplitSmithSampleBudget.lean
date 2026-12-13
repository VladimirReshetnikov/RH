import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleMoment

/-! Apply the moment inequality once with the actual orders and
once with all orders set to one. The resulting bounds concern
normalized mass and the unweighted number of classes. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

def denominatorBody : PTm 2 :=
  let u := fstT (var 1)
  common (fstT u) (sndT u) (sndT (var 1))

def squareTotal (a : PTm 2) (s e p : PTm n) :=
  ap2 (sumF (a*(sizes*sizes))) (classCount s e p) (data s e p)

ipra_subst squareTotal [subst_classCount,subst_data]

theorem denominator_at (s e p i : PTm n) :
    Γ ⊢[PRAAx] inst2 denominatorBody i (data s e p) ≐ common s e p := by
  ipra_eval [denominatorBody,data,subst_common]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem frequency_mass :
    Γ ⊢[PRAAx] le (sampleSize s e * sampleSize s e * common s e p)
      (mass s e p * squareTotal orderTable s e p) := by
  have u := sizes_sum s e hp
  refine le_congr (congrMul (congrMul u u) (.eqRefl _)) (.eqRefl _)
    (fiber_moment sizes orderTable weights denominatorBody (common_positive s e hp) ?_ ?_)
  · ipra_enter [_hi] using [subst_classCount,subst_data,subst_common]
    exact denominator_at _ _ _ _
  · ipra_enter [hi] with [hp] using [subst_classCount,subst_data,subst_common,subst_prime]
    exact (congrMul (.eqRefl _) (order_at _ _ _ _)).eqTrans (weight_exact _ _ hp hi)

theorem frequency_count :
    Γ ⊢[PRAAx] le (sampleSize s e * sampleSize s e)
      (classCount s e p * squareTotal one s e p) := by
  have u := sizes_sum s e hp
  refine le_congr ((Common.mul_one_right _).eqTrans (congrMul u u))
    (congrMul (sum_one_body _ _) (.eqRefl _))
    (fiber_moment sizes one one one (le_refl one) ?_ ?_)
  · ipra_enter [_hi]
    simp [inst2]
    exact .eqRefl _
  · ipra_enter [_hi]
    simp [inst2]
    exact one_mul _

#print axioms denominator_at
#print axioms frequency_mass
#print axioms frequency_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
