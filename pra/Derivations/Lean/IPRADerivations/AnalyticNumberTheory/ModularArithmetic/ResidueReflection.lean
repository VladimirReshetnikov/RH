import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler

/-! # Multiplication by minus one modulo a positive modulus

Reflection preserves the residue of a negated representative even at
the two endpoints of the interval. The unit and square identities
also hold when the modulus is one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_sub' eq_one_of_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minus_one_add (P : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] monus P one+one ≐ P :=
  (add_comm _ _).eqTrans (eq_add_of_le (Common.one_le_of_pos hP)).eqSymm

theorem remainder_multiple (P k : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] rem (P*k) P ≐ zero :=
  dvd_of_eq' hP (.eqRefl (P*k))

/-- The two formulas for a negative representative agree on the closed interval. -/
theorem reflect_multiply (P a : PTm n)
    (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (ha : Γ ⊢[PRAAx] le a P) :
    Γ ⊢[PRAAx] rem (monus P one*a) P ≐ rem (monus P a) P := by
  refine rem_eq_of_eq hP (k₁ := one) (k₂ := a) ?_
  ipra_lc 𝔞 a * natEq (minus_one_add P hP) + natEq (eq_add_of_le ha)

theorem minus_one_remainder_factor (q d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] rem (monus (q*d) one) q ≐ rem (monus q one) q := by
  have pos := Common.pos_of_one_le (Common.one_le_mul q d (Common.one_le_of_pos hq)
    (Common.one_le_of_pos hd))
  refine rem_eq_of_eq hq (k₁ := one) (k₂ := d) ?_
  ipra_lc natEq (minus_one_add (q*d) pos) - natEq (minus_one_add q hq)

theorem minus_one_unit (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] gcd (monus q one) q ≐ one := by
  have pos := Euler.gcd_positive_of_right (a := monus q one) hq
  have both := gcd_dvd_at pos
  exact eq_one_of_dvd_one pos (dvd_sub' pos
    (dvd_congr (eq_add_of_le (Common.one_le_of_pos hq)) both.andE₂) both.andE₁)

theorem reflected_square (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    let a := monus q one
    Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q := by
  intro a
  refine rem_eq_of_eq hq (k₁ := one) (k₂ := a) ?_
  ipra_lc (1 - 𝔞 a) * natEq (eq_add_of_le (Common.one_le_of_pos hq))

/-- In predecessor notation the congruence still holds modulo one. -/
theorem pred_square_congr (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] rem (pred q * pred q) q ≐ rem one q := by
  have e : Γ ⊢[PRAAx] monus q one ≐ pred q :=
    (monus_succ q zero).eqTrans (congrPred (monus_zero q))
  exact (congrAp2 remF (congrMul e e) (.eqRefl q)).eqSymm.eqTrans (reflected_square q hq)

/-- For a modulus of at least two, the reduced square is literally one. -/
theorem pred_square_rem (p : PTm n) (h2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (pred p * pred p) p ≐ one :=
  (pred_square_congr p (Common.pos_of_two_le h2)).eqTrans (Euler.rem_small h2 h2)

#print axioms pred_square_rem
#print axioms reflect_multiply
#print axioms minus_one_remainder_factor
#print axioms minus_one_unit
#print axioms reflected_square

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
