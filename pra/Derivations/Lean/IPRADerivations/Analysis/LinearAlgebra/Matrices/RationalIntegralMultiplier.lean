import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalContentMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitGraphGram

/-! # A finite multiplier for an integral selection

A unit graph divisor makes the row lattice order nonnegative.
Consequently the multiplier can stop as soon as the required orders
become nonpositive. The entire residual Gram order remains available
on both sides of that cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 27400

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (scalarOne)
open RationalGraphColumns (divisor cost_zero_of_unit)
open RationalLocalClearing (gram_nonzero)
open RationalLocalLattice (rowLatticeVal)
open RationalPrimeValuation (value one_value prescribed_outside value_power)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {Γ : List (Fm PTm 1)} (f : ZT 2) (X L r e N : PTm 1) {p : PTm 1}

theorem unit_multiplier_floor_of_le (t : ZT 1)
    (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r)
    (unit : Γ ⊢[PRAAx] divisor X L r ≐ one)
    (inside : Γ ⊢[PRAAx] lt p N ⟶ zle t (f.subst ![p,var 0]))
    (off : Γ ⊢[PRAAx] le N p ⟶ zle t (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle t
      (ZT.ofNat (two*e) * rowLatticeVal p X L r +
        value p (multiplier f X L r scalarOne e N)) := by
  ipra_cases (lt_or_le p N) as [early,late] with [hp,rank,unit,inside,off]
  · have eq := multiplier_at f X L r scalarOne e N hp early
    unfold content at eq
    ipra_zle zsl (inside.impE early) with ZT.toZ_eq eq + 𝔞 (two*e*r) * ZT.toZ_eq (one_value p hp).andE₂
  have lower := lattice_vs_clearing hp rank
  have cost := cost_zero_of_unit hp unit
  have eq := prescribed_outside (adjustedOrders f X L r scalarOne e) (var 0) N hp late
  unfold multiplier
  ipra_zle 𝔞 (two*e) * zsl lower + zsl (off.impE late) with ZT.toZ_eq eq - 𝔞 (two*e) * natEq cost

theorem unit_multiplier_floor (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r)
    (unit : Γ ⊢[PRAAx] divisor X L r ≐ one)
    (off : Γ ⊢[PRAAx] le N p ⟶ zle (f.subst ![p,var 0]) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (f.subst ![p,var 0])
      (ZT.ofNat (two*e) * rowLatticeVal p X L r +
        value p (multiplier f X L r scalarOne e N)) :=
  unit_multiplier_floor_of_le f X L r e N _ hp rank unit (.impI (by ipra_zle 0)) off

theorem integral_residual_floor (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r)
    (unit : Γ ⊢[PRAAx] divisor X L r ≐ one)
    (off : Γ ⊢[PRAAx] le N p ⟶ zle (f.subst ![p,var 0]) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (f.subst ![p,var 0] + ZT.ofNat e * residual p X L r)
      (value p (power (determinant (gram X L r) r) e) +
        value p (multiplier f X L r scalarOne e N)) := by
  have floor := unit_multiplier_floor f X L r e N hp rank unit off
  have scaled := value_power p (determinant (gram X L r) r) e hp (gram_nonzero rank)
  ipra_zle zsl floor with ZT.toZ_eq scaled.andE₂ + 𝔞 e * ZT.toZ_eq (gram_order hp rank).andE₂

#print axioms unit_multiplier_floor_of_le
#print axioms unit_multiplier_floor
#print axioms integral_residual_floor

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
