import IPRADerivations.Combinatorics.NewtonBernoulliRemainder

/-! # The linear coefficient of a power sum on an arithmetic progression

After multiplication by (k+1)! the sum of the first m powers is
m times the integer Newton coefficient plus m² times an explicit
integer. This identity needs no positivity or divisibility hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion subst_expansion)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k j : PTm n}

private theorem add_row (N a m : PTm n) (hj : Γ ⊢[PRAAx] le j k)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k)) * prefixSum N k a m j)
      (expansion m (betaSum N k a j) (remainderSum N k a m j))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k)) * prefixSum N k a m (succ j))
      (expansion m (betaSum N k a (succ j)) (remainderSum N k a m (succ j))) := by
  ipra_zlc [expansion] h + cleared_row N a m hj +
    𝔞 (fact (succ k)) * prefixSum_succ (Γ := Γ) N k a m j -
    𝔞 m * betaSum_succ (Γ := Γ) N k a j -
    𝔞 (m*m) * remainderSum_succ (Γ := Γ) N k a m j

theorem cleared_prefix (N a m : PTm n) (hj : Γ ⊢[PRAAx] le j (succ k)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k)) * prefixSum N k a m j)
      (expansion m (betaSum N k a j) (remainderSum N k a m j)) := by
  ipra_induct_upto j using [subst_prefixSum,subst_expansion,subst_betaSum,subst_remainderSum]
  · ipra_zlc [expansion] 𝔞 (fact (succ k)) * prefixSum_zero (Γ := Γ) N k a m -
      𝔞 m * betaSum_zero (Γ := Γ) N k a - 𝔞 (m*m) * remainderSum_zero (Γ := Γ) N k a m
  ipra_step [ih,hr] with [hj] using [subst_prefixSum,subst_expansion,subst_betaSum,
    subst_remainderSum,InductTactics.ztShift,ZT.subst_ofNat,fact,subst_ap2]
  exact add_row _ _ _ (Order.le_of_lt_succ (lt_of_lt_of_le hr hj)) ih

def remainder (N k a m : PTm n) := remainderSum N k a m (succ k)
ipra_subst remainder [subst_remainderSum]

theorem powerSum_expansion (N k a m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * powerSum N k a m))
      (expansion m (beta N k a) (remainder N k a m)) := by
  change Γ ⊢[PRAAx] ZT.eq _ (expansion m (betaSum N k a (succ k)) (remainderSum N k a m (succ k)))
  ipra_zlc cleared_prefix N a m (le_refl (Γ := Γ) (succ k)) -
    𝔞 (fact (succ k)) * prefix_eq_powerSum (Γ := Γ) N k a m

#print axioms cleared_prefix
#print axioms subst_remainder
#print axioms powerSum_expansion

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
