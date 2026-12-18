import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorExponent

/-! # Tail support of a rational product

It suffices to control the denominator primes of each unpowered factor.
The assembled denominator can be much larger than the cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply
  integralTerms subst_integralTerms integral_product denominator_valuation_zero)
open private integral_one from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open RationalNormalForm (denominator_positive)
open RationalScalarDeterminantGaussianEmbedding (product subst_product)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q N m u : PTm n} {f : PTm 2}

def nonnegativeTail (q N : PTm n) := Fm.all (prime (var 0) ⟶ le (Syn.shift N) (var 0) ⟶
  zle (ZT.ofNat zero) (value (var 0) (Syn.shift q)))

def integralTail (q N : PTm n) := Fm.all (prime (var 0) ⟶ le (Syn.shift N) (var 0) ⟶
  integral (var 0) (Syn.shift q))

def integralFactors (f : PTm 2) (m u N : PTm n) :=
  Fm.all (prime (var 0) ⟶ le (Syn.shift N) (var 0) ⟶
    integralTerms f (var 0) (Syn.shift u) (Syn.shift m))

ipra_subst nonnegativeTail [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_zle,ZT.subst_ofNat,
  subst_value]
ipra_subst integralTail [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_integral]
ipra_subst integralFactors [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_integralTerms]

theorem value_nonnegative_of_integral (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] integral p q) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p q) :=
  le_congr ((zero_add _).eqTrans (denominator_valuation_zero _ _ hp h)).eqSymm
    (add_zero _).eqSymm (zero_le _)

theorem integral_power (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integral p q) : Γ ⊢[PRAAx] integral p (power q k) := by
  ipra_induct k using [subst_integral,subst_power]
  · ipra_rw [power_zero] using [subst_integral]
    exact integral_one _ hp
  ipra_step [ih] with [hp,h] using [subst_prime,subst_integral,subst_power]
  ipra_rw [power_succ] using [subst_integral]
  exact integral_multiply _ _ _ hp ih h

theorem integralTail_of_cover (cover : Γ ⊢[PRAAx] lt (denominatorOf q) N) :
    Γ ⊢[PRAAx] integralTail q N := by
  unfold integralTail
  ipra_enter [hp,hn] with [cover] using [subst_denominatorOf]
  have small := le_trans cover hn
  exact .impI (lt_irrefl _ _ (le_trans small.wk (dvd_le' (Common.pos_of_two_le hp.wk.andE₁)
    Prf.hyp0 (Common.pos_of_one_le (denominator_positive _)))))

theorem nonnegativeTail_of_integral (h : Γ ⊢[PRAAx] integralTail q N) :
    Γ ⊢[PRAAx] nonnegativeTail q N := by
  unfold nonnegativeTail
  ipra_enter [hp,hn]
  exact value_nonnegative_of_integral hp ((h.allOpen.wk.wk.impE hp).impE hn)

theorem nonnegativeTail_of_cover (cover : Γ ⊢[PRAAx] lt (denominatorOf q) N) :
    Γ ⊢[PRAAx] nonnegativeTail q N :=
  nonnegativeTail_of_integral (integralTail_of_cover cover)

def factorsCovered (f : PTm 2) (m u N : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  lt (denominatorOf (inst2 f (var 0) (Syn.shift u))) (Syn.shift N))

ipra_subst factorsCovered [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_denominatorOf]

theorem integralFactors_of_cover (cover : Γ ⊢[PRAAx] factorsCovered f m u N) :
    Γ ⊢[PRAAx] integralFactors f m u N := by
  unfold integralFactors
  ipra_enter [hp,hn] with [cover] using [subst_factorsCovered]
  unfold integralTerms
  ipra_enter [hi] with [hp,hn,cover] using [subst_prime,subst_factorsCovered]
  ipra_scope i sh Δ
  have h : Δ ⊢[PRAAx] lt (denominatorOf (inst2 f (var 0) (Syn.shift (Syn.shift u)))) (Syn.shift (Syn.shift N)) := by
    unfold Δ Syn.shift
    ipra_elim cover at (var 0) with [hi] using [factorsCovered,subst_denominatorOf,subst_inst2]
  have small := le_trans h hn
  exact .impI (lt_irrefl _ _ (le_trans small.wk (dvd_le' (Common.pos_of_two_le hp.wk.andE₁)
    Prf.hyp0 (Common.pos_of_one_le (denominator_positive _)))))

theorem integralTail_product (k : PTm n) (hq : Γ ⊢[PRAAx] integralTail q N)
    (hf : Γ ⊢[PRAAx] integralFactors f m u N) :
    Γ ⊢[PRAAx] integralTail (multiply (power q k) (product f m u)) N := by
  unfold integralTail
  ipra_enter [hp,hn] using [subst_multiply,subst_power,subst_product]
  exact integral_multiply _ _ _ hp (integral_power _ hp ((hq.allOpen.wk.wk.impE hp).impE hn))
    (integral_product f _ _ _ hp ((hf.allOpen.wk.wk.impE hp).impE hn))

theorem nonnegativeTail_product (k : PTm n) (hq : Γ ⊢[PRAAx] integralTail q N)
    (hf : Γ ⊢[PRAAx] integralFactors f m u N) :
    Γ ⊢[PRAAx] nonnegativeTail (multiply (power q k) (product f m u)) N :=
  nonnegativeTail_of_integral (integralTail_product k hq hf)

#print axioms value_nonnegative_of_integral
#print axioms integral_power
#print axioms integralTail_of_cover
#print axioms nonnegativeTail_of_cover
#print axioms integralFactors_of_cover
#print axioms nonnegativeTail_product

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
