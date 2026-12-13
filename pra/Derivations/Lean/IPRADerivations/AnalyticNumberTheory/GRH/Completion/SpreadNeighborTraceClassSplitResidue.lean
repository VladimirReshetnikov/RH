import IPRADerivations.DiophantineNumberTheory.ReciprocityClasses
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler

/-! Recover a square root of the ordinary negative discriminant modulo p from the two progression congruences. Both square searches are native bounded searches. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory
open QuadraticSupplements (root_of_sign no_root_of_sign)
open QuadraticReciprocityGoal (signBit)
open FermatTwoSquares (mod4_parities root_minus_one rt)
open ReciprocityClasses (sign_cases reciprocity_one_left)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open ModularCertificate (rem_add_congr rem_mul_congr2)
open Coprime (dvd_mul')

theorem disc_prime : Γ ⊢[PRAAx] Primes.prime (num 9239 : PTm n) :=
  prime_num 9239 96 (by norm_num) (by norm_num) (by decide)

theorem disc_odd : Γ ⊢[PRAAx] par (num 9239 : PTm n) ≐ one := by
  have h : Γ ⊢[PRAAx] (num 9239 : PTm n) ≐ two * num 4619 + one := by ipra_ring
  exact (congrAp1 parF h).eqTrans (par_double_succ _)

theorem small_sign (h : Γ ⊢[PRAAx] rem p (num 9239) ≐ one) :
    Γ ⊢[PRAAx] signBit (num 9239) p ≐ zero := by
  have bound := (disc_prime (Γ := Γ)).andE₁
  have r := (congrAp2 remF (one_mul one) (.eqRefl _)).eqTrans
    ((Euler.rem_small bound bound).eqTrans h.eqSymm)
  exact .orE (sign_cases (num 9239) p) .hyp0
    (.botE _ ((no_root_of_sign (a := p) Prf.hyp0 bound.wk).impE r.wk))

def residue (p : PTm n) := wit PairProduct.sqB p (pairT p (num 9239))
def seed (p : PTm n) := residue p * rt p

theorem positive_square (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] rem p (two*two) ≐ one)
    (b : Γ ⊢[PRAAx] rem p (num 9239) ≐ one)
    (l : Γ ⊢[PRAAx] lt (num 9239) p) :
    Γ ⊢[PRAAx] rem (residue p * residue p) p ≐ rem (num 9239) p := by
  have e := reciprocity_one_left hp disc_prime disc_odd (Order.ne_symm (Common.ne_of_lt l)) a
  exact (root_of_sign (e.eqTrans (small_sign b))).andE₂

theorem seed_square (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] rem p (two*two) ≐ one)
    (b : Γ ⊢[PRAAx] rem p (num 9239) ≐ one)
    (l : Γ ⊢[PRAAx] lt (num 9239) p) :
    Γ ⊢[PRAAx] dvd p (seed p * seed p + num 9239) := by
  have u := prime_eq_succ_pred hp
  have v := mod4_parities a
  have d := dvd_mul' u (num 9239) (root_minus_one hp v.andE₁ v.andE₂)
  have e := rem_mul_congr2 u (positive_square hp a b l) (.eqRefl (rem (rt p*rt p) p))
  unfold seed
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans
    ((rem_add_congr u e (.eqRefl (rem (num 9239) p))).eqTrans ?_)
  · ipra_ring
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans d

#print axioms disc_prime
#print axioms seed_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
