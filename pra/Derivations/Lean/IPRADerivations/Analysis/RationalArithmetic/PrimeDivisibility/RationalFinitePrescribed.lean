import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFiniteCanonical

/-! # A primitive rational with prescribed signed valuations

The finite product realizes the prescribed integer at each prime below
the bound. The numerator and denominator are reduced together and the
code has trivial valuations at every discarded prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalFinitePart

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open BinomialLcm (PE PE_pos val_PE inst2_XE)
open Primes (prime)
open RationalPrimeValuation (value subst_value)
open RationalValueClearing (fraction fraction_value subst_fraction)
open Valuation (val isP_of_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N : PTm n}

def exponentProduct (D : PTm 2) (N x : PTm n) := ap2 (prodF (PE D)) N x

def prescribed (D : ZT 2) (N x : PTm n) :=
  fraction (exponentProduct D.pos N x) (exponentProduct D.neg N x)

ipra_subst exponentProduct
ipra_subst prescribed [subst_fraction,subst_exponentProduct]

theorem product_positive (D : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le one (exponentProduct D N x) :=
  Common.one_le_of_pos (PE_pos _ _ _)

theorem product_read (D : PTm 2) (x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] val p (exponentProduct D N x) ≐ inst2 D p x := by
  have h := val_PE hp D N x
  rw [inst2_XE] at h
  exact h.eqTrans ((congrMul ((congrMul (isP_of_prime hp) (.eqRefl _)).eqTrans (one_mul _))
    (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hi))).eqTrans (Common.mul_one_right _))

theorem value_prescribed (D : ZT 2) (x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] ZT.eq (value p (prescribed D N x)) (D.subst ![p,x]) := by
  have h := fraction_value hp (product_positive D.pos N x) (product_positive D.neg N x)
  apply ZT.derive
  unfold prescribed
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat,
    natEq (product_read _ _ hp hi),natEq (product_read _ _ hp hi)]
  rfl

theorem prescribed_tail (D : ZT 2) (x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] ZT.eq (value p (prescribed D N x)) (ZT.ofNat zero) := by
  have h := fraction_value hp (product_positive D.pos N x) (product_positive D.neg N x)
  have drop (b : PTm 2) : Γ ⊢[PRAAx] val p (exponentProduct b N x) ≐ zero :=
    (val_PE hp b N x).eqTrans (mul_eq_zero_of_right (Totatives.sg_le hi))
  apply ZT.derive
  unfold prescribed
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat,
    natEq (drop _),natEq (drop _),ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_zero]

#print axioms value_prescribed
#print axioms prescribed_tail

end LeanProofs.IPRA.Analysis.RationalFinitePart
