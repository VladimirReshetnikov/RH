import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompletions
import IPRADerivations.Foundations.PrefixWeights

/-! # Lifting a weight on an independent prefix to all bases

For a test on i columns, summation over full bases multiplies the sum
over independent i-frames by the exact number of completions. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.PrefixSum (low uniform weighted_sum subst_extensions low_at)
open LeanProofs.IPRA.Foundations.NaturalGram (dot subst_dot terms terms_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i : PTm n}

/-- Sum the weight of each independent packed i-frame. -/
def frameSum (f : PTm 2) (p N i z : PTm n) :=
  dot f (sgB keep) (pw (pw p N) i) z (data p N i)

ipra_subst frameSum [subst_dot,subst_data]

theorem uniform_bases (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] uniform (sgB keep) (sgB keep) (pw (pw p N) i) (pw (pw p N) (monus N i))
      (data p N N) (data p N i) (completionProduct p N i) := by
  unfold uniform
  ipra_enter [ht] with [hp,hi] using [Fermat.subst_prime,subst_extensions,subst_completionProduct,subst_data]
  exact completion_count hp hi ht

theorem frameSum_low (f : PTm 2) (z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] frameSum (low f) p N N (pairT (pw (pw p N) i) z) ≐
      completionProduct p N i * frameSum f p N i z := by
  refine Prf.eqTrans ?_ (weighted_sum _ _ (uniform_bases hp hi))
  exact congrAp2 _ ((congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans (pw_add _ _ _)) (.eqRefl _)

/-- The test on a full matrix need agree with the initial-column
test only on bases. -/
theorem sum_from_prefix (f g : PTm 2) (z y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw (pw p N) N)) ⟶
      independent (Syn.shift p) (Syn.shift N) (matrix (Syn.shift p) (Syn.shift N) (var 0))
        zero (Syn.shift N) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ inst2 f (rem (var 0) (Syn.shift (pw (pw p N) i))) (Syn.shift z))) :
    Γ ⊢[PRAAx] frameSum g p N N y ≐ completionProduct p N i * frameSum f p N i z := by
  refine Prf.eqTrans ?_ (frameSum_low f z hp hi)
  unfold frameSum dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] using [subst_data]
  refine (terms_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (terms_at _ _ _ _ _).eqSymm)
  rw [inst2_sgB]
  ipra_scope t sh Δ shifting [p,N]
  have a := h.allOpen
  simp only [Syn.shift,pw,subst_ap2] at a
  have e := a.wk.impE ht
  ipra_cases (eq_or_ne (inst2 keep t (data p' N' N')) zero) as [bad,ok] with [e]
  · exact (mul_eq_zero_of_right (sg_of_zero bad)).eqTrans (mul_eq_zero_of_right (sg_of_zero bad)).eqSymm
  exact congrMul ((e.impE (of_kept ok)).eqTrans (low_at _ _ _ _).eqSymm) (.eqRefl _)

#print axioms frameSum_low
#print axioms sum_from_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
