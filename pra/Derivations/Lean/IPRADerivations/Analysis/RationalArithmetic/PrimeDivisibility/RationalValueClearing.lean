import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalSignedBound
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCoprimeDenominators
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-! # Clearing a family with a common rational valuation floor

If the local values have valuation at least that of (C/D)^c and A/B
is integral, multiplying by ((A/B)/(C/D))^c clears them. The actual
value may be different at each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 980000

namespace LeanProofs.IPRA.Analysis.RationalValueClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply multiply_guard)
open RationalCoprimeDenominators (denominator_divides)
open RationalDeterminantPrimeIntegral (integral)
open RationalEnergyComparison (absolute_cross)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalNormalForm (normalize_well_formed denominator_positive)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeValuation (nonzero value congr_value value_of_representation value_power
  value_multiply subst_nonzero subst_value)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open Valuation (val)
open ValuationAdd (val_mono)
open ValuationMul (val_mul val_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B C D c y : PTm n}

def fraction (A B : PTm n) := normalize (ZT.ofNat A) B

def floorAt (p y c C D : PTm n) :=
  nonzero y ⋏ zle (ZT.ofNat c*(ZT.ofNat (val p C)-ZT.ofNat (val p D))) (value p y)

ipra_subst fraction [subst_normalize,ZT.subst_ofNat]
ipra_subst floorAt [subst_nonzero,ZT.subst_mul,ZT.subst_ofNat,
  ZT.subst_sub,FactorVector.subst_val,subst_value]

theorem fraction_cross (A : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    let q := fraction A B
    Γ ⊢[PRAAx] zabs (numeratorOf q)*B ≐ denominatorOf q*A := by
  intro q
  exact (mul_comm _ _).eqTrans ((absolute_cross (c := q)
    (normalize_preserves_value _ _ hb)).eqTrans (congrMul (.eqRefl _) (zabs_ofNat A)))

theorem fraction_size (A : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    let q := fraction A B
    Γ ⊢[PRAAx] le (denominatorOf q) B ⋏ le (zabs (numeratorOf q)) A := by
  intro q
  have den := dvd_le' (Common.pos_of_one_le (denominator_positive q))
    (denominator_divides q B (ZT.ofNat A) hb (normalize_well_formed _ _ hb)
      (normalize_preserves_value _ _ hb)) (Common.pos_of_one_le hb)
  exact .andI den (Common.mul_cancel_le hb
    (le_congr ((fraction_cross A hb).eqSymm.eqTrans (mul_comm _ _)) (.eqRefl _)
      (mul_le_mul_right A den)))

theorem fraction_value (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    let q := fraction A B
    Γ ⊢[PRAAx] nonzero q ⋏ ZT.eq (value p q) (ZT.ofNat (val p A)-ZT.ofNat (val p B)) := by
  intro q
  have h := value_of_representation p q B (ZT.ofNat A) hp
    (le_congr (.eqRefl one) (zabs_ofNat A).eqSymm ha) hb (normalize_preserves_value _ _ hb)
  refine .andI h.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat]
  simp only [ZT.toZ,natEq (val_congr p (zabs_ofNat (Γ := Γ) A))]

theorem floor_of_power (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (eq : Γ ⊢[PRAAx] rationalEq y (power (fraction C D) c)) :
    Γ ⊢[PRAAx] floorAt p y c C D := by
  have start := fraction_value hp hc hd
  have mul := value_power p _ c hp start.andE₁
  have h := congr_value p y _ hp mul.andE₁ eq
  refine .andI h.andE₁ ?_
  ipra_zle 0 with ZT.toZ_eq h.andE₂ + ZT.toZ_eq mul.andE₂ +
    𝔞 c*ZT.toZ_eq start.andE₂

theorem clears (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd B A) (h : Γ ⊢[PRAAx] floorAt p y c C D) :
    let q := fraction (A*D) (B*C)
    Γ ⊢[PRAAx] integral p (multiply (power q c) y) := by
  intro q
  have base := fraction_value hp (Common.one_le_mul _ _ ha hd) (Common.one_le_mul _ _ hb hc)
  have mul := value_power p q c hp base.andE₁
  have prod := value_multiply p _ y hp mul.andE₁ h.andE₁
  have e := val_mul hp (Common.pos_of_one_le ha) (Common.pos_of_one_le hd)
  have f := val_mul hp (Common.pos_of_one_le hb) (Common.pos_of_one_le hc)
  have share := val_mono hp.andE₁ (Common.pos_of_one_le hb) (Common.pos_of_one_le ha) div
  have lo : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (multiply (power q c) y)) := by
    ipra_zle zsl h.andE₂ + 𝔞 c*sl share with ZT.toZ_eq prod.andE₂ + ZT.toZ_eq mul.andE₂ +
      𝔞 c*ZT.toZ_eq base.andE₂ + 𝔞 c*natEq e - 𝔞 c*natEq f
  exact integral_of_nonnegative _ _ hp (multiply_guard _ _) (.impI lo.wk)

#print axioms fraction_size
#print axioms fraction_value
#print axioms floor_of_power
#print axioms clears

end LeanProofs.IPRA.Analysis.RationalValueClearing
