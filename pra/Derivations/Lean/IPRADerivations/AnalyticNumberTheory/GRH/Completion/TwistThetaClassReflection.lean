import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterUnitExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterDigits
import IPRADerivations.Core.RewriteTactics

/-! The negative residue is multiplication by the predecessor of the
modulus. Its retained exponent is either zero or exactly a half turn. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaClassReflection

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (gcd_reflect)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open GeneratedExponentTables (count rawAt)
open RetainedCharacterUnitExponent (exponent exponent_residue exponent_one exponent_product exponent_lt)
open RawExponentTableProgram (rawDigit totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minus_one_add (P : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] monus P one+one ≐ P :=
  (add_comm _ _).eqTrans (eq_add_of_le (Common.one_le_of_pos hP)).eqSymm

theorem remainder_multiple (P k : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] rem (P*k) P ≐ zero :=
  (div_mod_unique_at hP (show Γ ⊢[PRAAx] P*k ≐ P*k+zero by ipra_ring)
    (Order.zero_lt_of_eq_succ hP)).andE₂

private theorem rem_self (P : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] rem P P ≐ zero :=
  (congrAp2 remF (Common.mul_one_right P).eqSymm (.eqRefl P)).eqTrans (remainder_multiple P one hP)

/-- Multiplication by minus one and subtraction from the modulus give
identical residues on the full finite class interval. -/
theorem reflect_multiply (P a : PTm n)
    (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (ha : Γ ⊢[PRAAx] le a P) :
    Γ ⊢[PRAAx] rem (monus P one*a) P ≐ rem (monus P a) P :=
  rem_of_balanced_add hP (by ipra_lc 𝔞 a * natEq (minus_one_add P hP))
    ((add_comm _ _).eqTrans (eq_add_of_le ha).eqSymm) (.eqRefl _)
    ((remainder_multiple P a hP).eqTrans (rem_self P hP).eqSymm)

theorem minus_one_remainder_factor (q d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] rem (monus (q*d) one) q ≐ rem (monus q one) q :=
  rem_of_balanced_add hq
    (minus_one_add (q*d) (Common.pos_of_one_le (Common.one_le_mul q d (Common.one_le_of_pos hq)
      (Common.one_le_of_pos hd))))
    (minus_one_add q hq) (.eqRefl _) ((remainder_multiple q d hq).eqTrans (rem_self q hq).eqSymm)

theorem minus_one_unit (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] gcd (monus q one) q ≐ one := by
  ipra_rcases lt_or_eq_of_le (Common.one_le_of_pos hq) as lt | eq with [hq]
  · exact (gcd_reflect (Common.succ_pos zero) lt).eqTrans (gcd_one_left q)
  · let Δ := (one ≐ q) :: Γ
    have hzero : Δ ⊢[PRAAx] monus q one ≐ zero := by ipra_rw [← eq, monus_self]
    have remOne : Δ ⊢[PRAAx] rem one q ≐ zero := by ipra_rw [← eq, rem_self one (Common.succ_pos zero)]
    ipra_rw [hzero, ← remOne, gcd_rem hq one, gcd_one_left q]

private theorem reflected_square (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    let a := monus q one
    Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q := by
  intro a
  have back : Γ ⊢[PRAAx] monus q a ≐ one := by ipra_rw [← minus_one_add q hq, add_monus']
  ipra_rw [reflect_multiply q a hq (Common.monus_le_self q one), back]

theorem retained_minus_one_exponent (q o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let e := exponent q o (monus q one)
    Γ ⊢[PRAAx] (e ≐ zero) ⋎ (e+e ≐ totientT q) := by
  intro e
  let a := monus q one
  have hu := minus_one_unit q hq
  have hzero : Γ ⊢[PRAAx] rem (e+e) (totientT q) ≐ zero := by
    ipra_rw [← exponent_product q o a a hq ho hu hu, exponent_residue q o (a*a) one (reflected_square q hq),
      exponent_one q o ho]
  exact GeneratedRealCharacterDigits.zero_or_half e (totientT q) (phi_pos hq) (exponent_lt q o a hq ho hu) hzero

/-- The original parity digit is the one used by the actual observation
at minus one, also for the conductor-one packet. -/
theorem native_parity_digit (q o : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] rawDigit (rawAt q o) (totientT q) (monus q one) ≐ succ (exponent q o (monus q one)) := by
  let a := monus q one
  have ha : Γ ⊢[PRAAx] lt a q := by ipra_le! with [minus_one_add q hq]
  have remA := (div_mod_unique_at hq (show Γ ⊢[PRAAx] a ≐ q*zero+a by ipra_ring) ha).andE₂
  have u := RetainedCharacterUnitExponent.unit_digit q o a hq ho (minus_one_unit q hq)
  unfold RetainedCharacterUnitExponent.digit at u
  ipra_rw [remA] at u
  exact u

#print axioms reflect_multiply
#print axioms retained_minus_one_exponent
#print axioms native_parity_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaClassReflection
