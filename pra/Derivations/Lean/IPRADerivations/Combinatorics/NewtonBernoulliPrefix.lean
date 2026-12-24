import IPRADerivations.Combinatorics.NewtonBernoulliPoint
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Foundations.SignedParameterSum

/-! # Newton expansion for a sum of powers on an arithmetic progression

Pascal's rule replaces the guarded binomial C(i,j) in the pointwise
formula by C(m,j+1) in the sum over i < m. The guards handle m = 0
and all rows above m uniformly. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations
open BinomialLinear (sign subst_sign)
open Vandermonde (gb gb_above gb_pascal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerBody : PTm 2 :=
  let x : PTm 2 := var 1
  pw (sndT (sndT x) + var 0 * sndT (fstT x)) (fstT (sndT x))

theorem power_at (N k a i : PTm n) :
    Γ ⊢[PRAAx] inst2 powerBody i (parameters zero N k a) ≐ pw (a+i*N) k := by
  ipra_eval [powerBody,parameters,pw]

def powerSum (N k a m : PTm n) := ap2 (sumF powerBody) m (parameters zero N k a)
ipra_subst powerSum [subst_parameters]

theorem powerSum_zero (N k a : PTm n) : Γ ⊢[PRAAx] powerSum N k a zero ≐ zero :=
  sum_zero powerBody _

theorem powerSum_succ (N k a m : PTm n) :
    Γ ⊢[PRAAx] powerSum N k a (succ m) ≐ powerSum N k a m + pw (a+m*N) k :=
  (sum_succ' powerBody m _).eqTrans (congrAdd (.eqRefl _) (power_at N k a m))

def S' (N k a m j : PTm n) :=
  sign j * ZT.ofNat (gb m (succ j)) * signedRow N k a j

ipra_subst S' [subst_sign,gb,Stirling.gle,Binomial.binom,Binomial.bden,fact,subst_signedRow]

theorem S'_empty (N k a j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (S' N k a zero j) (ZT.ofNat zero) := by
  have h : Γ ⊢[PRAAx] gb zero (succ j) ≐ zero := gb_above (Common.one_le_succ j)
  ipra_lc [S'] ZT.toZ Γ (sign j) * ZT.toZ Γ (signedRow N k a j) * natEq h

theorem S'_pascal (N k a m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (S' N k a (succ m) j) (S' N k a m j + S N k a m j) := by
  ipra_lc [S',S] ZT.toZ Γ (sign j) * ZT.toZ Γ (signedRow N k a j) *
    natEq (gb_pascal (Γ := Γ) m j)

private def prefixBody : ZT 5 := S' (var 1) (var 2) (var 3) (var 4) (var 0)

def prefixSum (N k a m j : PTm n) := SignedParameterSum.sum prefixBody N k a m j
ipra_subst prefixSum [SignedParameterSum.subst_sum]

theorem prefixSum_zero (N k a m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (prefixSum N k a m zero) (ZT.ofNat zero) :=
  SignedParameterSum.initial prefixBody N k a m

theorem prefixSum_succ (N k a m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (prefixSum N k a m (succ j)) (prefixSum N k a m j + S' N k a m j) := by
  simpa only [prefixSum,prefixBody,subst_S',Syn.subst_var,Matrix.cons_val] using
    SignedParameterSum.step (Γ := Γ) prefixBody N k a m j

/-- Every truncation vanishes on the empty progression. -/
theorem prefixSum_empty (N k a j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (prefixSum N k a zero j) (ZT.ofNat zero) := by
  ipra_induct j (by trivial) using [subst_prefixSum]
  · exact prefixSum_zero _ _ _ _
  · ipra_step [ih] using [subst_prefixSum]
    ipra_scope r _ Δ shifting [N,k,a]
    ipra_zlc [Syn.shift,N',k',a',r,Δ] prefixSum_succ (Γ := Δ) N' k' a' zero r + ih + S'_empty (Γ := Δ) N' k' a' r

/-- The forward difference of a truncated prefix expansion is the
pointwise expansion truncated at the same number of rows. -/
theorem prefixSum_pascal (N k a m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (prefixSum N k a (succ m) j)
      (prefixSum N k a m j + partialSum N k a m j) := by
  ipra_induct j (by trivial) using [subst_prefixSum,subst_partialSum]
  · ipra_zlc prefixSum_zero (Γ := Γ) N k a (succ m) - prefixSum_zero (Γ := Γ) N k a m -
      partialSum_zero (Γ := Γ) N k a m
  · ipra_step [ih] using [subst_prefixSum,subst_partialSum]
    ipra_scope r _ Δ shifting [N,k,a,m]
    ipra_zlc [Syn.shift,N',k',a',m',r,Δ] prefixSum_succ (Γ := Δ) N' k' a' (succ m') r -
      prefixSum_succ (Γ := Δ) N' k' a' m' r - partialSum_succ (Γ := Δ) N' k' a' m' r +
      ih + S'_pascal (Γ := Δ) N' k' a' m' r

/-- The first k+1 Newton rows sum the kth powers on [0,m). -/
theorem prefix_eq_powerSum (N k a m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (prefixSum N k a m (succ k)) (ZT.ofNat (powerSum N k a m)) := by
  ipra_induct m (by trivial) using [subst_prefixSum,subst_powerSum]
  · ipra_lc ZT.toZ_eq (prefixSum_empty (Γ := Γ) N k a (succ k)) - natEq (powerSum_zero (Γ := Γ) N k a)
  · ipra_step [ih] using [subst_prefixSum,subst_powerSum]
    ipra_scope i _ Δ shifting [N,k,a]
    ipra_lc [Syn.shift,N',k',a',i,Δ] ZT.toZ_eq (prefixSum_pascal (Γ := Δ) N' k' a' i (succ k')) + ZT.toZ_eq ih +
      ZT.toZ_eq (point (Γ := Δ) N' k' a' i) - natEq (powerSum_succ (Γ := Δ) N' k' a' i)

#print axioms power_at
#print axioms powerSum_zero
#print axioms powerSum_succ
#print axioms S'_empty
#print axioms S'_pascal
#print axioms prefixSum_zero
#print axioms prefixSum_succ
#print axioms prefixSum_empty
#print axioms prefixSum_pascal
#print axioms prefix_eq_powerSum

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
