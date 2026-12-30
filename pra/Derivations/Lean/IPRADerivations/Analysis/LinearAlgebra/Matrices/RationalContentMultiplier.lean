import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredContent
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorExponent

/-! # Meeting prescribed orders from a rectangular row lattice

Use the signed content of the measured columns to reduce the prime
orders needed from an additional multiplier. No determinant of the
integral Smith span enters the exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalPrimeValuation (nonzero value value_nonnegative_of_lt prescribed
  prescribed_at prescribed_nonzero prescribed_outside)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (denominatorOf)

variable {Γ : List (Fm PTm 1)} (f : ZT 2) (X L r c e N : PTm 1) {p : PTm 1}

def adjustedOrders :=
  f - ZT.ofNat (Syn.shift (two*e)) *
    content (var 0) (Syn.shift X) (Syn.shift L) (Syn.shift r) (Syn.shift c)

def multiplier := prescribed (adjustedOrders f X L r c e) (var 0) N

theorem multiplier_nonzero : Γ ⊢[PRAAx] nonzero (multiplier f X L r c e N) :=
  prescribed_nonzero _ _ _

theorem multiplier_at (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] ZT.eq (value p (multiplier f X L r c e N))
      (f.subst ![p,var 0] - ZT.ofNat (two*e) * content p X L r c) := by
  simpa only [multiplier,adjustedOrders,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_content,
    subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero] using
    prescribed_at (adjustedOrders f X L r c e) (var 0) N hp hi

theorem meets_target (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (power (normalized X L r c) e)) N)
    (off : Γ ⊢[PRAAx] le N p ⟶ zle (f.subst ![p,var 0]) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (f.subst ![p,var 0]) (value p (power (normalized X L r c) e) +
      value p (multiplier f X L r c e N)) := by
  ipra_cases (lt_or_le p N) as [early,late] with [hp,rank,hc,cover,off]
  · have paid := normalized_power_floor e hp rank hc
    have eq := multiplier_at f X L r c e N hp early
    ipra_zle zsl paid with ZT.toZ_eq eq
  · have h := value_nonnegative_of_lt hp (lt_of_lt_of_le cover late)
    have eq := prescribed_outside (adjustedOrders f X L r c e) (var 0) N hp late
    have low := off.impE late
    unfold multiplier
    ipra_zle zsl h + zsl low with ZT.toZ_eq eq

#print axioms multiplier_nonzero
#print axioms multiplier_at
#print axioms meets_target

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
