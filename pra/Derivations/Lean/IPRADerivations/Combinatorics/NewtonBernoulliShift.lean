import IPRADerivations.Combinatorics.NewtonBernoulliCoefficient
import IPRADerivations.Combinatorics.NewtonBernoulliPowerShift

/-! # The binomial shift of the integral Newton coefficients

The degree-i coefficient has multiplier (i+1)!. Bring every term
to the common multiplier (k+1)! and compare the two linear terms
in the progression length. All degrees and starting values are
object-language terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion subst_expansion)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos fact_dvd_fact)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (zabs)
open Binomial (binom bden)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k i j : PTm n}

def shiftWeight (k i : PTm n) :=
  binom k i * quo (fact (succ k)) (fact (succ i))
ipra_subst shiftWeight [binom,bden,fact]

theorem shiftWeight_exact (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] fact (succ k) * binom k i ≐ shiftWeight k i * fact (succ i) := by
  refine (congrMul (fact_dvd_fact (Order.succ_le_succ hi)) (.eqRefl _)).eqTrans ?_
  unfold shiftWeight
  ipra_ring

theorem shiftWeight_self (k : PTm n) : Γ ⊢[PRAAx] shiftWeight k k ≐ one :=
  (congrMul (BinomialIdentities.binom_self' k) (Division.quo_eq_mul (fact_pos (succ k))
    (Common.mul_one_right _).eqSymm)).eqTrans (one_mul _)

private def coefficientFamily : ZT 5 :=
  ZT.ofNat (shiftWeight (var 2) (var 0)) * beta (var 1) (var 0) (var 3)

def shiftSum (N k a j : PTm n) := SignedParameterSum.sum coefficientFamily N k a zero j
ipra_subst shiftSum [SignedParameterSum.subst_sum]

theorem shiftSum_zero (N k a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (shiftSum N k a zero) (ZT.ofNat zero) :=
  SignedParameterSum.initial _ _ _ _ _

theorem shiftSum_succ (N k a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (shiftSum N k a (succ i))
      (shiftSum N k a i + ZT.ofNat (shiftWeight k i) * beta N i a) := by
  simpa only [shiftSum,coefficientFamily,ZT.subst_mul,ZT.subst_ofNat,subst_shiftWeight,
    subst_beta,Syn.subst_var,Matrix.cons_val] using
    SignedParameterSum.step (Γ := Γ) coefficientFamily N k a zero i

private def tailFamily : ZT 5 :=
  ZT.ofNat (shiftWeight (var 2) (var 0)) * remainder (var 1) (var 0) (var 3) (var 4)

def shiftTail (N k a m j : PTm n) := SignedParameterSum.sum tailFamily N k a m j
ipra_subst shiftTail [SignedParameterSum.subst_sum]

private theorem shiftTail_succ (N k a m i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (shiftTail N k a m (succ i))
      (shiftTail N k a m i + ZT.ofNat (shiftWeight k i) * remainder N i a m) := by
  simpa only [shiftTail,tailFamily,ZT.subst_mul,ZT.subst_ofNat,subst_shiftWeight,
    subst_remainder,Syn.subst_var,Matrix.cons_val] using
    SignedParameterSum.step (Γ := Γ) tailFamily N k a m i

private theorem add_degree (N a m : PTm n) (hi : Γ ⊢[PRAAx] le i k)
    (ih : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * shiftedPowers N k a m i))
      (expansion m (shiftSum N k a i) (shiftTail N k a m i))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * shiftedPowers N k a m (succ i)))
      (expansion m (shiftSum N k a (succ i)) (shiftTail N k a m (succ i))) := by
  ipra_lc [expansion] ZT.toZ_eq ih +
    𝔞 (fact (succ k)) * natEq (shiftedPowers_succ (Γ := Γ) N k a m i) +
    𝔞 (powerSum N i a m) * natEq (shiftWeight_exact hi) +
    𝔞 (shiftWeight k i) * ZT.toZ_eq (powerSum_expansion (Γ := Γ) N i a m) -
    𝔞 m * ZT.toZ_eq (shiftSum_succ (Γ := Γ) N k a i) -
    𝔞 (m*m) * ZT.toZ_eq (shiftTail_succ (Γ := Γ) N k a m i)

theorem shiftedPowers_expansion (N a m : PTm n) (hj : Γ ⊢[PRAAx] le j (succ k)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * shiftedPowers N k a m j))
      (expansion m (shiftSum N k a j) (shiftTail N k a m j)) := by
  ipra_induct_upto j using [subst_shiftedPowers,subst_expansion,subst_shiftSum,subst_shiftTail]
  · have t : Γ ⊢[PRAAx] ZT.eq (shiftTail N k a m zero) (ZT.ofNat zero) :=
      SignedParameterSum.initial _ _ _ _ _
    ipra_lc [expansion] 𝔞 (fact (succ k)) * natEq (shiftedPowers_zero (Γ := Γ) N k a m) -
      𝔞 m * ZT.toZ_eq (shiftSum_zero (Γ := Γ) N k a) - 𝔞 (m*m) * ZT.toZ_eq t
  ipra_step [ih,hr] with [hj] using [subst_shiftedPowers,subst_expansion,subst_shiftSum,
    subst_shiftTail,InductTactics.ztShift,ZT.subst_ofNat,fact,subst_ap2]
  exact add_degree _ _ _ (Order.le_of_lt_succ (lt_of_lt_of_le hr hj)) ih

/-- The top degree occurs with coefficient one, including at degree zero. -/
theorem shift (N k a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (beta N k (succ a)) (shiftSum N k a (succ k)) := by
  let m := succ (zabs (beta N k (succ a) - shiftSum N k a (succ k)))
  exact Algebra.IntegerLinearTerm.compare (powerSum_expansion N k (succ a) m)
    (shiftedPowers_expansion N a m (le_refl (succ k)))
    (ZT.eq_of_parts (congrMul (.eqRefl _) (powerSum_shift N k a m)) (.eqRefl _)) (le_refl m)

#print axioms shiftWeight_exact
#print axioms shiftWeight_self
#print axioms subst_shiftSum
#print axioms shiftSum_zero
#print axioms shiftSum_succ
#print axioms shiftedPowers_expansion
#print axioms shift

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
