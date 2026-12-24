import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonNormalized
import IPRADerivations.Combinatorics.NewtonBernoulliEndpoint

/-! # Endpoint correction for normalized Newton coefficients

Moving the starting point from zero to N adds (mN)^k to the
power sum. At degree one this changes the linear coefficient by
exactly the denominator. All higher degrees give matching values. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli
  (beta shiftScale powerSum shift_powerSum powerSum_expansion remainder endpoints)
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.Analysis
open Products (fact)
open RationalArithmetic (add add_guard)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalRepresentations (represents_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

private theorem degree_one (N : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (beta N one N) (beta N one zero + ZT.ofNat (denominator N zero)) := by
  let d := beta N one zero + ZT.ofNat (denominator N zero)
  let m := succ (zabs (beta N one N - d))
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact two * powerSum N one N m))
      (expansion m d (remainder N one zero m)) := by
    ipra_lc [expansion,d,denominator,shiftScale] 𝔞 (fact two) *
      (natEq (shift_powerSum (Γ := Γ) N zero m) + natEq (pw_one (Γ := Γ) (m*N))) +
      ZT.toZ_eq (powerSum_expansion (Γ := Γ) N one zero m)
  exact Algebra.IntegerLinearTerm.compare (powerSum_expansion N one N m) e (ZT.derive rfl) (le_refl m)

theorem endpoint_succ (m : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] value N (succ m) N ≐ value N (succ m) zero := by
  have hd := denominator_pos (succ m) hn
  refine canonical_equal _ _ _ _ _ _ (value_guard _ _ hn) (value_guard _ _ hn)
    (normalize_preserves_value (-(beta N (succ (succ m)) N)) _ hd)
    (normalize_preserves_value (-(beta N (succ (succ m)) zero)) _ hd) hd hd ?_
  ipra_lc -𝔞 (denominator N (succ m)) * ZT.toZ_eq (endpoints (Γ := Γ) N m)

theorem endpoint_zero (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] value N zero zero ≐ add (value N zero N) scalarOne := by
  have hd := denominator_pos zero hn
  have rhs := represents_add (value N zero N) scalarOne (-(beta N one N)) (ZT.ofNat one)
    (denominator N zero) one (normalize_preserves_value _ _ hd)
    (normalize_preserves_value _ _ (le_refl one))
  refine canonical_equal _ _ _ _ _ _ (value_guard zero zero hn) (add_guard _ _)
    (normalize_preserves_value (-(beta N one zero)) _ hd) rhs hd
    (Common.one_le_mul _ _ hd (le_refl one)) ?_
  ipra_lc 𝔞 (denominator N zero) * ZT.toZ_eq (degree_one (Γ := Γ) N)

#print axioms endpoint_succ
#print axioms endpoint_zero

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
