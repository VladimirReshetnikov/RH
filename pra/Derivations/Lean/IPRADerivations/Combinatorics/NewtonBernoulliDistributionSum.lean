import IPRADerivations.Combinatorics.NewtonBernoulliPrefix
import IPRADerivations.Core.FixedSumTactics

/-! # Splitting a progression into residue classes

Extending a progression of length h·m by one block adds the terms
at h·m+j for j<h. Each is h^k times the next term of the progression
starting at a+jN with step h·N. This also handles h=0 and k=0. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def progressionBody : PTm 2 :=
  let x : PTm 2 := fstT (var 1)
  let N := fstT (fstT x)
  powerSum (sndT (var 1) * N) (sndT (fstT x)) (fstT (sndT x) + var 0 * N) (sndT (sndT x))

theorem progression_at (N k a h m j : PTm n) :
    Γ ⊢[PRAAx] inst2 progressionBody j (pairT (parameters N k a m) h) ≐
      powerSum (h*N) k (a+j*N) m := by
  ipra_eval [progressionBody,parameters,subst_powerSum]

def progressionSum (N k a h m : PTm n) :=
  ap2 (sumF progressionBody) h (pairT (parameters N k a m) h)

ipra_subst progressionSum [subst_parameters]

theorem progressionSum_zero (N k a h : PTm n) :
    Γ ⊢[PRAAx] progressionSum N k a h zero ≐ zero := by
  unfold progressionSum
  ipra_sum_zero [_hj] using [subst_parameters]
  exact (progression_at _ _ _ _ _ _).eqTrans (powerSum_zero _ _ _)

private theorem block_entry (N k a h m j : PTm n) :
    Γ ⊢[PRAAx] pw h k * inst2 progressionBody j (pairT (parameters N k a m) h) +
        inst2 (offB powerBody) j (pairT (h*m) (parameters zero (h*N) k (h*a))) ≐
      pw h k * inst2 progressionBody j (pairT (parameters N k a (succ m)) h) := by
  have base : Γ ⊢[PRAAx] h*a + (h*m+j)*(h*N) ≐ h*(a+j*N+m*(h*N)) := by ipra_ring
  have last := (inst2_offB_pair (Γ := Γ) powerBody j (h*m) (parameters zero (h*N) k (h*a))).eqTrans
    ((power_at _ _ _ _).eqTrans ((congrAp2 powF (.eqRefl k) base).eqTrans (pw_mul_bases _ _ _)))
  have old := progression_at (Γ := Γ) N k a h m j
  have more := (progression_at (Γ := Γ) N k a h (succ m) j).eqTrans (powerSum_succ _ _ _ _)
  ipra_lc natEq last + 𝔞 (pw h k) * (natEq old - natEq more)

private theorem distribution_step (N k a h m : PTm n)
    (ih : Γ ⊢[PRAAx] powerSum (h*N) k (h*a) (h*m) ≐ pw h k * progressionSum N k a h m) :
    Γ ⊢[PRAAx] powerSum (h*N) k (h*a) (h*succ m) ≐ pw h k * progressionSum N k a h (succ m) := by
  refine (SumTactics.sum_mul_succ_right powerBody h m (parameters zero (h*N) k (h*a))).eqTrans
    ((congrAdd ih (.eqRefl _)).eqTrans ?_)
  unfold progressionSum
  ipra_sum_lin_fixed on h [_hj] using [subst_parameters,pw,subst_ap2]
  exact block_entry _ _ _ _ _ _

/-- Distribute the h·m progression terms among h progressions of length m. -/
theorem powerSum_distribution (N k a h m : PTm n) :
    Γ ⊢[PRAAx] powerSum (h*N) k (h*a) (h*m) ≐ pw h k * progressionSum N k a h m := by
  ipra_induct m (by trivial) using [subst_powerSum,subst_progressionSum,pw,subst_ap2]
  · exact (SumTactics.sum_zero_mul_right powerBody h (parameters zero (h*N) k (h*a))).eqTrans
      ((congrMul (.eqRefl (pw h k)) (progressionSum_zero N k a h)).eqTrans (mul_zero _)).eqSymm
  · ipra_step [ih] using [subst_powerSum,subst_progressionSum,pw,subst_ap2]
    exact distribution_step _ _ _ _ _ ih

#print axioms progression_at
#print axioms progressionSum_zero
#print axioms powerSum_distribution

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
