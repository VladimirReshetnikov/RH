import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalValueClearing
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerRoot

/-! # Keep the prime factors below a cutoff

The positive rational representative has the original signed value
at every retained prime and zero value elsewhere. Record both
discarded integer factors for the change in absolute value. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalFinitePart

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le' eq_of_dvd')
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open PhiLower (prime_two)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (denominator_positive normalize_well_formed)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeValuation (nonzero value)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalValueClearing (fraction fraction_cross fraction_value subst_fraction)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p q H : PTm n}

def keep (N H : PTm n) := PrimePowerRoot.product N H one
def discard (N H : PTm n) := quo H (keep N H)
def part (N q : PTm n) := fraction (keep N (zabs (numeratorOf q))) (keep N (denominatorOf q))

ipra_subst keep [PrimePowerRoot.subst_product]
ipra_subst discard [quo,subst_ap2]
ipra_subst part [subst_fraction,subst_zabs,subst_numeratorOf,subst_denominatorOf]

theorem positive (N H : PTm n) : Γ ⊢[PRAAx] le one (keep N H) :=
  PrimePowerRoot.positive _ _ _

theorem divides (N : PTm n) (h : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] dvd (keep N H) H :=
  dvd_congr_left (Common.pw_one _) (PrimePowerRoot.power_dvd N h (le_refl one))

theorem split (N : PTm n) (h : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] H ≐ keep N H * discard N H :=
  eq_of_dvd' (Common.pos_of_one_le (positive N H)) (divides N h)

theorem discard_positive (N : PTm n) (h : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one (discard N H) := by
  have e := Common.pos_of_one_le (positive (Γ := Γ) N H)
  exact Division.le_quo_of_mul_le e (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
    (dvd_le' e (divides N h) (Common.pos_of_one_le h)))

theorem kept (H : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] val p (keep N H) ≐ val p H :=
  (PrimePowerRoot.valuation H one hp hi).eqTrans
    (Division.quo_eq_mul (Common.succ_pos zero) (one_mul _).eqSymm)

theorem dropped (H : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] val p (keep N H) ≐ zero :=
  (BinomialLcm.val_PE hp PrimePowerRoot.exponent N (pairT H one)).eqTrans
    (mul_eq_zero_of_right (Totatives.sg_le hi))

theorem live (N q : PTm n) : Γ ⊢[PRAAx] nonzero (part N q) :=
  (fraction_value prime_two (positive _ _) (positive _ _)).andE₁

theorem value_part (q : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] ZT.eq (value p (part N q)) (value p q) := by
  have h := fraction_value hp (positive N (zabs (numeratorOf q))) (positive N (denominatorOf q))
  apply ZT.derive
  unfold part
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (kept _ hp hi),
    natEq (kept _ hp hi)]
  rfl

theorem value_tail (q : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] ZT.eq (value p (part N q)) (ZT.ofNat zero) := by
  have h := fraction_value hp (positive N (zabs (numeratorOf q))) (positive N (denominatorOf q))
  apply ZT.derive
  unfold part
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (dropped _ hp hi),
    natEq (dropped _ hp hi),ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_zero]

theorem integral_part (q : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] integral p (part N q) := by
  apply integral_of_nonnegative p _ hp (normalize_well_formed _ _ (positive _ _))
  refine .impI ?_
  exact PolynomialBisection.zle_congr rfl (ZT.toZ_eq (value_tail q hp hi).wk).symm
    (PolynomialBisection.zle_refl _)

theorem cross (N : PTm n) (hq : Γ ⊢[PRAAx] nonzero q) :
    let A := zabs (numeratorOf q)
    let B := denominatorOf q
    let u := part N q
    Γ ⊢[PRAAx] zabs (numeratorOf u)*(B*discard N A) ≐
      A*discard N B*denominatorOf u := by
  intro A B u
  have e := fraction_cross (keep N A) (positive (Γ := Γ) N B)
  change Γ ⊢[PRAAx] zabs (numeratorOf u)*keep N B ≐ denominatorOf u*keep N A at e
  refine (congrMul (.eqRefl _) (congrMul (split N (denominator_positive q)) (.eqRefl _))).eqTrans ?_
  refine Prf.eqTrans ?_ (congrMul (congrMul (split N hq).eqSymm (.eqRefl _)) (.eqRefl _))
  refine Prf.eqTrans ?_ ((congrMul e (.eqRefl (discard N A*discard N B))).eqTrans ?_)
  · ipra_ring
  · ipra_ring

#print axioms value_part
#print axioms integral_part
#print axioms cross

end LeanProofs.IPRA.Analysis.RationalFinitePart
