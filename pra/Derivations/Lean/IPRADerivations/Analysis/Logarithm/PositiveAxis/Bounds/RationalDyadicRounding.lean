import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFactors
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmTest
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter
import IPRADerivations.Foundations.CeilingDivision

/-! # Dyadic upper rounding with a signed logarithmic bound

Round A/B upwards on the mesh of denominator 2^⌈log₂ B⌉. For A,B ≥ 1
this increases the logarithm by at most one, even when A/B is below one.
Every rounded code is integral at all odd primes. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.RationalDyadicRounding

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_not_dvd_power)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.CeilingDivision
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRootSchedule (binaryLength subst_binaryLength binary_length_correct)
open RationalDeterminantPrimeIntegral (integral integral_normalize integralTerms)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalLogarithmRate (scalarFactors under under_dyadic_scaled under_mono under_normalize under_weaken)
open RationalPrimeValuation (integralFactors integralTail)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B D N p : PTm n} {α : ZT n}

def den (B : PTm n) := pw two (binaryLength B)
def numAt (A B : PTm n) := ceilDiv (A*den B) B
def scalar (A B : PTm n) := normalize (ZT.ofNat (numAt A B)) (den B)

ipra_subst den [pw,subst_ap2,subst_binaryLength]
ipra_subst numAt [subst_ceilDiv,subst_den]
ipra_subst scalar [subst_normalize,ZT.subst_ofNat,subst_numAt,subst_den]

theorem den_positive (B : PTm n) : Γ ⊢[PRAAx] le one (den B) :=
  pw_one_le Common.one_le_two _

theorem bounds (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (A*den B) (B*numAt A B) ⋏ lt (B*numAt A B) (two*(A*den B)) := by
  have room := le_trans (binary_length_correct B).andE₁
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (den B) ha))
  refine .andI (ceilDiv_mul _ _ hb) (lt_of_lt_of_le (ceilDiv_lt_add _ _ hb) ?_)
  exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (le_refl _) room)

theorem price (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] under A B D α) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf (scalar A B))) (denominatorOf (scalar A B))
      D (α+ZT.ofNat D) := by
  have twice : Γ ⊢[PRAAx] under two one D (ZT.ofNat D) :=
    under_dyadic_scaled (W := one) hd Common.one_le_two
      (le_congr (.eqRefl _) (pw_one two).eqSymm (le_refl _)) (by ipra_zle 0)
  have ha := h.andE₁.andE₁
  have hb := h.andE₁.andE₂
  have pos := ceilDiv_pos (Common.one_le_mul _ _ ha (den_positive B)) hb
  refine under_normalize (under_mono (.andI pos (den_positive B))
    (RationalLogarithmRate.product hd h twice) ?_)
  exact le_congr (by ipra_ring) (by ipra_ring) (le_of_lt (bounds ha hb).andE₂)

theorem integral_at (A B : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt two p) :
    Γ ⊢[PRAAx] integral p (scalar A B) :=
  integral_normalize _ _ _ hp (den_positive B)
    (prime_not_dvd_power _ _ _ hp (Common.not_dvd_of_lt Common.one_le_two h))

theorem tail (A B : PTm n) (hn : Γ ⊢[PRAAx] lt two N) :
    Γ ⊢[PRAAx] integralTail (scalar A B) N := by
  unfold integralTail
  ipra_enter [hp,hi] with [hn] using [subst_scalar,two]
  exact integral_at _ _ hp (le_trans hn hi)

theorem integral_factors (a b : PTm 2) (m u : PTm n) (hn : Γ ⊢[PRAAx] lt two N) :
    Γ ⊢[PRAAx] integralFactors (scalar a b) m u N := by
  unfold integralFactors integralTerms
  ipra_enter [hp,hi] with [hn] using [two]
  ipra_enter [_hj] with [hp,hi,hn] using [subst_prime,two]
  rw [inst2,subst_scalar]
  exact integral_at _ _ hp (le_trans hn hi)

theorem price_factors (a b : PTm 2) (m u z : PTm n) (cost : ZB)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      under (inst2 a (var 0) (Syn.shift u)) (inst2 b (var 0) (Syn.shift u))
        (Syn.shift D) (cost.val (var 0) (Syn.shift z)-ZT.ofNat (Syn.shift D)))) :
    Γ ⊢[PRAAx] scalarFactors (scalar a b) cost m u D z := by
  unfold scalarFactors
  ipra_enter [hi] with [hd]
  rw [inst2,subst_scalar]
  exact under_weaken hd (price hd (h.allOpen.wk.impE hi)) (by ipra_zle [Syn.shift] 0)

#print axioms bounds
#print axioms price
#print axioms integral_at
#print axioms tail
#print axioms integral_factors
#print axioms price_factors

end LeanProofs.IPRA.Analysis.RationalDyadicRounding
