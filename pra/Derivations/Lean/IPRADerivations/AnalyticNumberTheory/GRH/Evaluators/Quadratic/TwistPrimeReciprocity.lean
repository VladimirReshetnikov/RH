import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiNumeratorProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.TwistPrimeResidues
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.CoprimePairs
import IPRADerivations.DiophantineNumberTheory.ReciprocityClasses
import IPRADerivations.Core.LogicTactics

/-! # Signed reciprocity for a twist prime in the class seven modulo eight -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPrimeReciprocity

open_ipra
open JacobiCharacter (positive negative prime_parts subst_positive subst_negative)
open JacobiNumeratorProduct (law_at_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (not_dvd_prime)
open LeanProofs.IPRA.DiophantineNumberTheory
open ReciprocityClasses (qr_equal_left qr_opposite sign_cases)
open Coprime (gcd_comm_one)
open QuadraticReciprocity (sign_eq)
open QuadraticReciprocityGoal (assumptions signBit)
open QuadraticSupplements (minus_one_law rb_of_sign_zero rb_of_sign_one)
open UnitInvolution (unit_of_lt)
open WilsonProduct (pred_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The reflected numerator `-q` is represented in modulus `p` by `(p-1)q`. -/
abbrev reciprocityParts (p q : PTm n) : Fm PTm n :=
  (positive q p ≐ positive p (pred p*q)) ⋏ (negative q p ≐ negative p (pred p*q))

private theorem unit_parts (p a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (unit : Γ ⊢[PRAAx] gcd a p ≐ one) :
    Γ ⊢[PRAAx] (positive p a ≐ monus one (signBit p a)) ⋏ (negative p a ≐ signBit p a) := by
  have complement : Γ ⊢[PRAAx] GaussLemma.rb p a ≐ monus one (signBit p a) := by
    ipra_rcases sign_cases p a as h | h
    · exact (rb_of_sign_zero h).eqTrans (monus_eq_of_right_zero h).eqSymm
    · exact (rb_of_sign_one h).eqTrans
        (((congrMonus (.eqRefl one) h).eqTrans (monus_self one)).eqSymm)
  have parts := prime_parts p a hp
  rw [inst2_quadP, inst2_quadM] at parts
  ipra_split
  · ipra_rw [parts.andE₁, eqb_of_eq unit, complement]
    ipra_ring
  · ipra_rw [parts.andE₂, eqb_of_eq unit, (sign_eq p a).eqSymm]
    ipra_ring

private theorem reflected_product (p q : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx]
      (positive p (pred p*q) ≐ positive p (pred p)*positive p q+negative p (pred p)*negative p q) ⋏
      (negative p (pred p*q) ≐ positive p (pred p)*negative p q+negative p (pred p)*positive p q) :=
  law_at_prime p (pred p) q hp odd

private theorem at_distinct (p q : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hq : Γ ⊢[PRAAx] Primes.prime q) (op : Γ ⊢[PRAAx] par p ≐ one)
    (residue : Γ ⊢[PRAAx] rem q (num 8) ≐ num 7) (hne : Γ ⊢[PRAAx] neg (p ≐ q)) :
    Γ ⊢[PRAAx] reciprocityParts p q := by
  have oq := (TwistPrimeResidues.half_at_class q residue).andE₂
  have oqHalf := TwistPrimeResidues.half_odd_at_class q residue
  have qr : Γ ⊢[PRAAx] assumptions p q := .andI hp (.andI hq (.andI op (.andI oq hne)))
  have atP := unit_parts p q hp
    (gcd_comm_one (Common.pos_of_two_le hq.andE₁) (gcd_prime hp (not_dvd_prime hp hq hne)))
  have atQ := unit_parts q p hq
    (gcd_comm_one (Common.pos_of_two_le hp.andE₁) (gcd_prime hq (not_dvd_prime hq hp (Order.ne_symm hne))))
  have atMinus := unit_parts p (pred p) hp
    (unit_of_lt hp (pred_pos hp.andE₁) (Common.pred_lt (Common.pos_of_two_le hp.andE₁)))
  have minusSign := minus_one_law hp op
  have product := reflected_product p q hp op
  ipra_rcases par_cases (half p) as ev | od with [oqHalf, qr, atP, atQ, atMinus, minusSign, product]
  · have signs := qr_equal_left qr ev
    have m := minusSign.eqTrans ev
    have pos := atMinus.andE₁.eqTrans (monus_eq_of_right_zero m)
    have neg := atMinus.andE₂.eqTrans m
    ipra_split
    · ipra_rw [product.andE₁, atP.andE₁, atQ.andE₁, pos, neg, signs]
      ipra_ring
    · ipra_rw [product.andE₂, atP.andE₂, atQ.andE₂, pos, neg, signs]
      ipra_ring
  · have sum := qr_opposite qr od oqHalf
    have fromP := (congrMonus sum.eqSymm (.eqRefl (signBit p q))).eqTrans (add_monus' _ _)
    have fromQ := (congrMonus sum.eqSymm (.eqRefl (signBit q p))).eqTrans (add_monus _ _)
    have m := minusSign.eqTrans od
    have pos := atMinus.andE₁.eqTrans ((congrMonus (.eqRefl one) m).eqTrans (monus_self one))
    have neg := atMinus.andE₂.eqTrans m
    ipra_split
    · ipra_rw [product.andE₁, atP.andE₂, atQ.andE₁, pos, neg, fromQ]
      ipra_ring
    · ipra_rw [product.andE₂, atP.andE₁, atQ.andE₂, pos, neg, fromP]
      ipra_ring

private theorem at_diagonal (p : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) : Γ ⊢[PRAAx] reciprocityParts p p := by
  have zeroMask := CoprimePairs.gcd_self_two hp.andE₁
  have pos : Γ ⊢[PRAAx] positive p p ≐ zero := mul_eq_zero_of_left zeroMask
  have neg : Γ ⊢[PRAAx] negative p p ≐ zero := mul_eq_zero_of_left zeroMask
  have product := reflected_product p p hp odd
  ipra_split
  · ipra_rw [product.andE₁, pos, neg]
    ipra_ring
  · ipra_rw [product.andE₂, pos, neg]
    ipra_ring

/-- Both parts of `(p/q)` agree with those of `(-q/p)` for every odd prime `p`
when the twist prime `q` is seven modulo eight. Both parts vanish when `p = q`. -/
theorem reflected_at_prime (p q : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hq : Γ ⊢[PRAAx] Primes.prime q) (odd : Γ ⊢[PRAAx] par p ≐ one)
    (residue : Γ ⊢[PRAAx] rem q (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] reciprocityParts p q := by
  ipra_rcases eq_or_ne p q as same | hne with [hp, hq, odd, residue]
  · have self := at_diagonal p hp odd
    ipra_eqSubst (reciprocityParts (Syn.shift p) (var 0)) using same, self
      [reciprocityParts, subst_positive, subst_negative, subst_ap1, Syn.subst_inst_shift]
  · exact at_distinct p q hp hq odd residue hne

#print axioms reflected_at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPrimeReciprocity
