import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePartSum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul
import IPRADerivations.Core.Conjunction

/-! # Recovering prime parts from product identities

The equation a b = q^m d with q ∤ d forces both factors to be
positive. Their q-parts account for the full power, including when
one of the factors already divides q^m. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum

open_ipra
open Primes (prime)
open Valuation (val pw_val_pos cof_eq cof_not_dvd cof_eq_succ_pred coprime_prime_power_cofactor)
open ValuationMul (val_mul val_unique_all divisor_of_power)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul coprime_pow_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a b c d m x : PTm n}

theorem part_split (hq : Γ ⊢[PRAAx] prime q) (ha : Γ ⊢[PRAAx] le one a) :
    let t := part q a
    let u := quo a t
    Γ ⊢[PRAAx] le one t ⋏ le one u ⋏ a ≐ t*u ⋏ gcd t u ≐ one ⋏ gcd q u ≐ one := by
  intro t u
  have pos := Common.pos_of_one_le ha
  exact ipra_and [Common.one_le_of_pos (pw_val_pos (m := a) hq.andE₁),
    Common.one_le_of_pos (cof_eq_succ_pred hq.andE₁ pos),cof_eq (m := a) hq.andE₁,
    coprime_prime_power_cofactor hq pos,gcd_prime hq (cof_not_dvd hq.andE₁ pos)]

theorem coprime_part_of_lt (x : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (ha : Γ ⊢[PRAAx] le one a) (small : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] gcd a (part q x) ≐ one :=
  coprime_pow_right (Gcd.coprime_symm (gcd_prime hq (Common.not_dvd_of_lt ha small))) (val q x)

theorem part_mul (hq : Γ ⊢[PRAAx] prime q) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] part q (a*b) ≐ part q a * part q b :=
  (congrAp2 powF (val_mul hq (Common.pos_of_one_le ha) (Common.pos_of_one_le hb))
    (.eqRefl q)).eqTrans (pw_add _ _ _)

theorem part_of_dvd_power (hq : Γ ⊢[PRAAx] prime q)
    (div : Γ ⊢[PRAAx] dvd a (pw q m)) : Γ ⊢[PRAAx] part q a ≐ a :=
  (divisor_of_power hq div).andE₁.eqSymm

theorem part_of_split (hq : Γ ⊢[PRAAx] le two q)
    (eq : Γ ⊢[PRAAx] x ≐ pw q m*d) (unit : Γ ⊢[PRAAx] neg (dvd q d)) :
    Γ ⊢[PRAAx] part q x ≐ pw q m :=
  congrAp2 powF (val_unique_all hq eq unit) (.eqRefl q)

theorem positive_factors (h : Γ ⊢[PRAAx] le one (a*b)) :
    Γ ⊢[PRAAx] le one a ⋏ le one b := by
  have p := Common.pos_of_one_le h
  exact .andI (Common.one_le_of_pos (pos_of_eq_mul p (mul_comm a b)))
    (Common.one_le_of_pos (pos_of_eq_mul p (.eqRefl (a*b))))

theorem factors_of_split (hq : Γ ⊢[PRAAx] le two q)
    (eq : Γ ⊢[PRAAx] a*b ≐ pw q m*d) (unit : Γ ⊢[PRAAx] neg (dvd q d)) :
    Γ ⊢[PRAAx] le one a ⋏ le one b := by
  have hd : Γ ⊢[PRAAx] le one d :=
    LeanProofs.IPRA.Order.lt_of_le_of_ne (zero_le d)
      (.impI (.impE unit.wk (dvd_congr Prf.hyp0 (rem_zero q))))
  have power := pw_one_le (le_trans Common.one_le_two hq) m
  exact positive_factors (le_congr (.eqRefl one) eq.eqSymm (Common.one_le_mul _ _ power hd))

theorem parts_of_pair (hq : Γ ⊢[PRAAx] prime q)
    (eq : Γ ⊢[PRAAx] a*b ≐ pw q m*d) (unit : Γ ⊢[PRAAx] neg (dvd q d)) :
    Γ ⊢[PRAAx] part q a * part q b ≐ pw q m := by
  have p := factors_of_split hq.andE₁ eq unit
  exact (part_mul hq p.andE₁ p.andE₂).eqSymm.eqTrans (part_of_split hq.andE₁ eq unit)

theorem parts_of_triple (hq : Γ ⊢[PRAAx] prime q)
    (eq : Γ ⊢[PRAAx] a*b*c ≐ pw q m*d) (unit : Γ ⊢[PRAAx] neg (dvd q d)) :
    Γ ⊢[PRAAx] part q a * part q b * part q c ≐ pw q m := by
  have p := positive_factors (factors_of_split hq.andE₁ eq unit).andE₁
  exact (congrMul (part_mul hq p.andE₁ p.andE₂).eqSymm (.eqRefl _)).eqTrans
    (parts_of_pair hq eq unit)

theorem divisor_times_part (hq : Γ ⊢[PRAAx] prime q) (div : Γ ⊢[PRAAx] dvd a (pw q m))
    (eq : Γ ⊢[PRAAx] a*b ≐ pw q m*d) (unit : Γ ⊢[PRAAx] neg (dvd q d)) :
    Γ ⊢[PRAAx] a * part q b ≐ pw q m :=
  (congrMul (part_of_dvd_power hq div).eqSymm (.eqRefl _)).eqTrans (parts_of_pair hq eq unit)

#print axioms part_split
#print axioms coprime_part_of_lt
#print axioms part_mul
#print axioms part_of_dvd_power
#print axioms part_of_split
#print axioms positive_factors
#print axioms factors_of_split
#print axioms parts_of_pair
#print axioms parts_of_triple
#print axioms divisor_times_part

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum
