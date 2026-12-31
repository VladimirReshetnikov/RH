import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SubstCommand

/-! # Containing the prime divisors of a product of powers

To exclude a prime from a product it suffices to exclude it from
an integer divisible by each base. The exponent sizes do not
enter the test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDivisorSupport

open_ipra
open FactorVector (prime_dvd_pw subst_dvd)
open Fermat (subst_prime)
open ModularArithmetic (prime_not_dvd_mul)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y M N p : PTm n}

def supportedBy (x M : PTm n) :=
  Fm.all (prime (var 0) ⟶ neg (dvd (var 0) (Syn.shift M)) ⟶ neg (dvd (var 0) (Syn.shift x)))

ipra_subst supportedBy [subst_prime,subst_dvd]

theorem avoid (h : Γ ⊢[PRAAx] supportedBy x M)
    (hp : Γ ⊢[PRAAx] prime p) (miss : Γ ⊢[PRAAx] neg (dvd p M)) :
    Γ ⊢[PRAAx] neg (dvd p x) := by
  ipra_elim h at p with [hp,miss] using [supportedBy,subst_prime,subst_dvd]

theorem of_dvd (h : Γ ⊢[PRAAx] dvd x M) : Γ ⊢[PRAAx] supportedBy x M := by
  unfold supportedBy
  ipra_enter [_hp,miss,d] with [h] using [subst_prime,subst_dvd]
  exact miss.impE (dvd_trans_all d h)

theorem support_one (M : PTm n) : Γ ⊢[PRAAx] supportedBy one M := by
  unfold supportedBy
  ipra_enter [hp,_miss] using [subst_prime,subst_dvd]
  exact Common.not_dvd_one hp.andE₁

theorem support_mul (a : Γ ⊢[PRAAx] supportedBy x M) (b : Γ ⊢[PRAAx] supportedBy y M) :
    Γ ⊢[PRAAx] supportedBy (x*y) M := by
  unfold supportedBy
  ipra_enter [hp,miss] with [a,b] using [subst_prime,subst_dvd,subst_supportedBy]
  exact prime_not_dvd_mul hp (avoid a hp miss) (avoid b hp miss)

theorem support_pow (e : PTm n) (a : Γ ⊢[PRAAx] supportedBy x M) :
    Γ ⊢[PRAAx] supportedBy (pw x e) M := by
  unfold supportedBy
  ipra_enter [hp,miss,d] with [a] using [subst_prime,subst_dvd,subst_supportedBy,pw]
  exact (avoid a hp miss).impE (prime_dvd_pw hp d)

theorem away_of_rem_one (hp : Γ ⊢[PRAAx] le two p) (d : Γ ⊢[PRAAx] dvd M N)
    (r : Γ ⊢[PRAAx] rem p N ≐ one) : Γ ⊢[PRAAx] neg (dvd p M) := by
  ipra_enter [u] with [hp,d,r]
  exact (Common.not_dvd_one hp).impE
    (dvd_congr r ((rem_rem_of_dvd (dvd_trans_all u d)).eqTrans (dvd_refl _)))

#print axioms subst_supportedBy
#print axioms avoid
#print axioms of_dvd
#print axioms support_one
#print axioms support_mul
#print axioms support_pow
#print axioms away_of_rem_one

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDivisorSupport
