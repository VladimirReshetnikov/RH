import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameShare

/-! The tuples without a primitive member lose a factor
of two per block of places. This uses only integer powers
and a single-place bound. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

private theorem decay_step (C D t i : PTm n)
    (upper : Γ ⊢[PRAAx] le C D)
    (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D))
    (ih : Γ ⊢[PRAAx] le ((t+i)*pw C i) (t*pw D i)) :
    Γ ⊢[PRAAx] le ((t+succ i)*pw C (succ i)) (t*pw D (succ i)) := by
  ipra_rw* [pw_succ]
  ipra_le 𝔞 D*sl ih + 𝔞 (pw C i)*(sl gap + (𝔞 i+1)*sl upper)

private theorem decay (C D t i : PTm n)
    (upper : Γ ⊢[PRAAx] le C D) (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D)) :
    Γ ⊢[PRAAx] le ((t+i)*pw C i) (t*pw D i) := by
  ipra_induct_upto i
  · ipra_rw [pw_zero,pw_zero]
    ipra_le!
  · ipra_step [ih,hi] with [upper,gap]
    exact decay_step _ _ _ _ upper gap ih

theorem half (C D t : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (upper : Γ ⊢[PRAAx] le C D) (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D)) :
    Γ ⊢[PRAAx] le (two*pw C t) (pw D t) := by
  have h := decay C D t t upper gap
  refine Common.mul_cancel_le ht ?_
  ipra_le sl h

theorem rare (C D K t u s : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (upper : Γ ⊢[PRAAx] le C D) (gap : Γ ⊢[PRAAx] le (t*C+D) (t*D))
    (scale : Γ ⊢[PRAAx] le (K*K) (pw two u))
    (places : Γ ⊢[PRAAx] le (t*u) s) :
    Γ ⊢[PRAAx] le (K*K*pw C s) (pw D s) := by
  have b := pw_le_pw u (half C D t ht upper gap)
  ipra_rw [pw_mul_bases] at b
  ipra_rw* [pw_pow] at b
  have e := eq_add_of_le places
  ipra_rw [e]
  ipra_rw* [pw_add]
  have c := pw_le_pw (monus s (t*u)) upper
  ipra_le 𝔞 (pw C (t*u))*𝔞 (pw C (monus s (t*u)))*sl scale +
    𝔞 (pw C (monus s (t*u)))*sl b + 𝔞 (pw D (t*u))*sl c

#print axioms half
#print axioms rare

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
