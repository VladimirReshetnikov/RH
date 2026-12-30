import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralMultiplier

/-! # Upper bounds for the multiplier of an integral selection

On the primes below the cutoff the multiplier needs at most the prescribed
order. Any local savings relative to a repeated order remain available
after passing to the corresponding power of the prescribed product. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (scalarOne)
open RationalGraphColumns (divisor cost_zero_of_unit)
open RationalPrimeValuation (value one_value prescribed prescribed_nonzero prescribed_at
  prescribed_outside value_power)
open RationalScalarPowerGaussianEmbedding (power)

variable {Γ : List (Fm PTm 1)} (f : ZT 2) {X L r : PTm 1} (e N : PTm 1) {p : PTm 1}

theorem unit_multiplier_le (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N)
    (rank : Γ ⊢[PRAAx] fullColumns X L r) (unit : Γ ⊢[PRAAx] divisor X L r ≐ one) :
    Γ ⊢[PRAAx] zle (value p (multiplier f X L r scalarOne e N)) (f.subst ![p,var 0]) := by
  have eq := multiplier_at f X L r scalarOne e N hp hi
  have cost := cost_zero_of_unit hp unit
  unfold content at eq
  ipra_zle 𝔞 (two*e) * zsl (lattice_vs_clearing hp rank)
    with -ZT.toZ_eq eq - 𝔞 (two*e*r) * ZT.toZ_eq (one_value p hp).andE₂ - 𝔞 (two*e) * natEq cost

theorem multiplier_le_power (g : ZT 2) (k : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (early : Γ ⊢[PRAAx] lt p N ⟶ zle (value p (multiplier f X L r scalarOne e N))
      (ZT.ofNat k*g.subst ![p,var 0])) :
    Γ ⊢[PRAAx] zle (value p (multiplier f X L r scalarOne e N))
      (value p (power (prescribed g (var 0) N) k)) := by
  have scale := (value_power p _ k hp (prescribed_nonzero g (var 0) N)).andE₂
  ipra_cases (lt_or_le p N) as [hi,late] with [hp,early,scale]
  · have read := prescribed_at g (var 0) N hp hi
    ipra_zle zsl (early.impE hi) with ZT.toZ_eq scale + 𝔞 k * ZT.toZ_eq read
  have left := prescribed_outside (adjustedOrders f X L r scalarOne e) (var 0) N hp late
  have right := prescribed_outside g (var 0) N hp late
  unfold multiplier
  ipra_zle 0 with ZT.toZ_eq scale + 𝔞 k * ZT.toZ_eq right - ZT.toZ_eq left

#print axioms unit_multiplier_le
#print axioms multiplier_le_power

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
