import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterUnitExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterDigits

/-! The negative residue is multiplication by the predecessor of the
modulus. Its retained exponent is either zero or exactly a half turn. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaClassReflection

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (gcd_reflect monus_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open GeneratedExponentTables (count rawAt)
open RetainedCharacterUnitExponent (exponent exponent_residue exponent_one exponent_product exponent_lt)
open RawExponentTableProgram (rawDigit totientT subst_rawDigit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minus_one_add (P : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] monus P one+one ≐ P :=
  (add_comm _ _).eqTrans (eq_add_of_le (Common.one_le_of_pos hP)).eqSymm

theorem remainder_multiple (P k : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] rem (P*k) P ≐ zero :=
  (div_mod_unique_at hP (show Γ ⊢[PRAAx] P*k ≐ P*k+zero by ipra_ring)
    (Order.zero_lt_of_eq_succ hP)).andE₂

/-- Multiplication by minus one and subtraction from the modulus give
identical residues on the full finite class interval. -/
theorem reflect_multiply (P a : PTm n)
    (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (ha : Γ ⊢[PRAAx] le a P) :
    Γ ⊢[PRAAx] rem (monus P one*a) P ≐ rem (monus P a) P := by
  have lhs : Γ ⊢[PRAAx] monus P one*a+a ≐ P*a := by
    ipra_lc 𝔞 a * natEq (minus_one_add P hP)
  have rhs : Γ ⊢[PRAAx] monus P a+a ≐ P :=
    (add_comm _ _).eqTrans (eq_add_of_le ha).eqSymm
  have rightRem : Γ ⊢[PRAAx] rem P P ≐ zero :=
    (congrAp2 remF (Common.mul_one_right P).eqSymm (.eqRefl P)).eqTrans (remainder_multiple P one hP)
  exact rem_of_balanced_add hP lhs rhs (.eqRefl _) ((remainder_multiple P a hP).eqTrans rightRem.eqSymm)

theorem minus_one_remainder_factor (q d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] rem (monus (q*d) one) q ≐ rem (monus q one) q := by
  have hP := Common.pos_of_one_le (Common.one_le_mul q d (Common.one_le_of_pos hq) (Common.one_le_of_pos hd))
  have rq : Γ ⊢[PRAAx] rem q q ≐ zero :=
    (congrAp2 remF (Common.mul_one_right q).eqSymm (.eqRefl q)).eqTrans (remainder_multiple q one hq)
  exact rem_of_balanced_add hq (minus_one_add (q*d) hP) (minus_one_add q hq) (.eqRefl _)
    ((remainder_multiple q d hq).eqTrans rq.eqSymm)

theorem minus_one_unit (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] gcd (monus q one) q ≐ one := by
  ipra_rcases lt_or_eq_of_le (Common.one_le_of_pos hq) as lt | eq with [hq]
  · exact (gcd_reflect (Common.succ_pos zero) lt).eqTrans (gcd_one_left q)
  · have hzero : _ ⊢[PRAAx] monus q one ≐ zero :=
      (congrMonus eq.eqSymm (.eqRefl one)).eqTrans (monus_self one)
    have remOne : _ ⊢[PRAAx] rem one q ≐ zero :=
      (congrAp2 remF eq (.eqRefl q)).eqTrans
        ((congrAp2 remF (Common.mul_one_right q).eqSymm (.eqRefl q)).eqTrans (remainder_multiple q one hq))
    exact (congrGcd hzero (.eqRefl q)).eqTrans
      ((congrGcd remOne.eqSymm (.eqRefl q)).eqTrans ((gcd_rem hq one).eqTrans (gcd_one_left q)))

private theorem reflected_square (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    let a := monus q one
    Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q := by
  intro a
  have back : Γ ⊢[PRAAx] monus q a ≐ one :=
    (congrMonus (minus_one_add q hq).eqSymm (.eqRefl a)).eqTrans (add_monus' one a)
  exact (reflect_multiply q a hq (Common.monus_le_self q one)).eqTrans
    (congrAp2 remF back (.eqRefl q))

theorem retained_minus_one_exponent (q o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let e := exponent q o (monus q one)
    Γ ⊢[PRAAx] (e ≐ zero) ⋎ (e+e ≐ totientT q) := by
  intro e
  let a := monus q one
  have hu := minus_one_unit q hq
  have he := exponent_lt q o a hq ho hu
  have sq := exponent_residue q o (a*a) one (reflected_square q hq)
  have hzero : Γ ⊢[PRAAx] rem (e+e) (totientT q) ≐ zero :=
    (exponent_product q o a a hq ho hu hu).eqSymm.eqTrans (sq.eqTrans (exponent_one q o ho))
  exact GeneratedRealCharacterDigits.zero_or_half e (totientT q) (phi_pos hq) he hzero

/-- The original parity digit is the one used by the actual observation
at minus one, also for the conductor-one packet. -/
theorem native_parity_digit (q o : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] rawDigit (rawAt q o) (totientT q) (monus q one) ≐ succ (exponent q o (monus q one)) := by
  let a := monus q one
  have ha : Γ ⊢[PRAAx] lt a q :=
    le_of_eq_add (d := zero) ((minus_one_add q hq).eqSymm.eqTrans (by ipra_ring))
  have remA : Γ ⊢[PRAAx] rem a q ≐ a := (div_mod_unique_at hq
    (show Γ ⊢[PRAAx] a ≐ q*zero+a by ipra_ring) ha).andE₂
  have aligned : Γ ⊢[PRAAx] rawDigit (rawAt q o) (totientT q) a ≐ RetainedCharacterUnitExponent.digit q o a := by
    unfold RetainedCharacterUnitExponent.digit
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl _, .eqRefl _, remA.eqSymm] using [subst_rawDigit]
  exact aligned.eqTrans (RetainedCharacterUnitExponent.unit_digit q o a hq ho (minus_one_unit q hq))

#print axioms reflect_multiply
#print axioms retained_minus_one_exponent
#print axioms native_parity_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaClassReflection
