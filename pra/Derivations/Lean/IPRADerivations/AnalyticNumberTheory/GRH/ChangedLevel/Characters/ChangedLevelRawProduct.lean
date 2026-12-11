import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawExtensionality
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-! Changing level preserves pointwise multiplication of the literal
raw exponent packets, including the target modulus's support mask. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRawProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open ChangedLevelExponentPacket
  (liftRaw liftDigit liftDigitsBounded liftRaw_bounded liftRaw_table_entry subst_liftDigit subst_liftRaw)
open ChangedLevelExponentPacketBounds (totient_scale)
open ChangedLevelExponentPacketValidity (digitMul_units)
open ChangedLevelUnitProducts (unit_project)
open RawExponentTableProgram (rawBound rawDigit rawTable rawTable_entry totientT subst_rawTable subst_rawDigit subst_totientT)
open RawCharacterVerifier (digitMulT)
open RetainedCharacterDigitProduct (successor_bit zero_bit digit_product_zero_left)
open RetainedCharacterRawProduct (laws subst_laws rawProduct raw_product_digit raw_product_bound support_at subst_rawProduct)
open RetainedCharacterRawExtensionality (raw_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Lift the word after reading its actual source radix digits. -/
def liftCode (q Q A : PTm n) := liftRaw (rawTable A q (totientT q)) q Q

ipra_subst liftCode [subst_liftRaw, subst_rawTable, subst_totientT]

private abbrev digit (q A r : PTm n) := rawDigit A (totientT q) r

private theorem lift_digit_bound (q Q A r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (divides : Γ ⊢[PRAAx] dvd q Q) :
    Γ ⊢[PRAAx] lt (liftDigit (rawTable A q (totientT q)) q Q r) (succ (totientT Q)) := by
  let h := totientT q
  let H := totientT Q
  let v := quo H h
  let a := entry (rawTable A q h) (rem r q)
  let b := eqb (gcd r Q) one
  have he := rawTable_entry A q h (rem r q) (rem_lt' hq r)
  have hd : Γ ⊢[PRAAx] lt (digit q A (rem r q)) (succ h) := rem_lt' (Common.succ_pos h) _
  have ha : Γ ⊢[PRAAx] le a h := Order.le_of_lt_succ (lt_congr he.eqSymm (.eqRefl _) hd)
  have hh := AnalyticNumberTheory.Order.phi_pos hq
  have before : Γ ⊢[PRAAx] lt (monus a one) h := by
    have hle := le_congr (.eqRefl a) ((hh.eqTrans (succ_eq_add_one _)).eqTrans (add_comm _ _)) ha
    exact lt_congr (.eqRefl _) hh.eqSymm (Order.lt_succ_of_le (Order.monus_le_of_le_add hle))
  have scale := totient_scale q Q hq hQ divides
  have small : Γ ⊢[PRAAx] lt (monus a one*v) H :=
    lt_congr (.eqRefl _) scale.andE₂.eqSymm (Order.mul_lt_mul_right scale.andE₁ before)
  have left : Γ ⊢[PRAAx] le (b*succ (monus a one*v)) (succ (monus a one*v)) :=
    le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (Common.eqb_le_one _ _))
  exact Order.lt_succ_of_le (le_trans left small)

private theorem digit_bounds (q Q A : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (divides : Γ ⊢[PRAAx] dvd q Q) :
    Γ ⊢[PRAAx] liftDigitsBounded (rawTable A q (totientT q)) q Q := by
  unfold liftDigitsBounded
  ipra_enter [_hr] with [hq, hQ, divides] using [subst_liftDigit, subst_rawTable, subst_totientT]
  exact lift_digit_bound (Syn.shift q) (Syn.shift Q) (Syn.shift A) (var 0) hq hQ divides

/-- Read the lifted digit directly from the original source raw code. -/
theorem lift_code_at (q Q A r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (divides : Γ ⊢[PRAAx] dvd q Q) (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] digit Q (liftCode q Q A) r ≐
      eqb (gcd r Q) one * succ (monus (digit q A (rem r q)) one * quo (totientT Q) (totientT q)) := by
  let C := rawTable A q (totientT q)
  have e := liftRaw_table_entry C q Q r (digit_bounds q Q A hq hQ divides) hr
  have read := rawTable_entry A q (totientT q) (rem r q) (rem_lt' hq r)
  exact (rawTable_entry (liftCode q Q A) Q (totientT Q) r hr).eqSymm.eqTrans
    (e.eqTrans (congrMul (.eqRefl _) (congrSucc (congrMul (congrMonus read (.eqRefl one)) (.eqRefl _)))))

private theorem rem_scale (h v x : PTm n) (hh : Γ ⊢[PRAAx] h ≐ succ (pred h))
    (hv : Γ ⊢[PRAAx] le one v) : Γ ⊢[PRAAx] rem (x*v) (h*v) ≐ rem x h*v := by
  have d := LeanProofs.IPRA.div_mod_at (x := x) hh
  have factor : Γ ⊢[PRAAx] x*v ≐ (h*v)*quo x h+rem x h*v :=
    (congrMul d.andE₁ (.eqRefl v)).eqTrans (by ipra_ring)
  have pos := Common.pos_of_one_le (Common.one_le_mul h v (Common.one_le_of_pos hh) hv)
  exact (LeanProofs.IPRA.div_mod_unique_at pos factor (Order.mul_lt_mul_right hv d.andE₂)).andE₂

private theorem product_lift_at (q Q A B r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (divides : Γ ⊢[PRAAx] dvd q Q) (hA : Γ ⊢[PRAAx] laws q A) (hB : Γ ⊢[PRAAx] laws q B)
    (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] digit Q (liftCode q Q (rawProduct q A B)) r ≐
      digit Q (rawProduct Q (liftCode q Q A) (liftCode q Q B)) r := by
  let h := totientT q
  let H := totientT Q
  let v := quo H h
  let s := rem r q
  let a := digit q A s
  let b := digit q B s
  let x := monus a one
  let y := monus b one
  let C := liftCode q Q A
  let D := liftCode q Q B
  have hrq := rem_lt' hq r
  have readA := lift_code_at q Q A r hq hQ divides hr
  have readB := lift_code_at q Q B r hq hQ divides hr
  have readProd := lift_code_at q Q (rawProduct q A B) r hq hQ divides hr
  have right := raw_product_digit Q C D r hQ hr
  have scale := totient_scale q Q hq hQ divides
  ipra_rcases (eq_or_ne (gcd r Q) one) as unitR | nonunit
    with [hq, divides, hA, hB, hrq, readA, readB, readProd, right, scale]
  · have u := eqb_of_eq unitR
    have unitS := unit_project hq divides unitR
    have left := raw_product_digit q A B s hq hrq
    have posA := (support_at q A s hA hrq).eqTrans (eqb_of_eq unitS)
    have posB := (support_at q B s hB hrq).eqTrans (eqb_of_eq unitS)
    have prod := left.eqTrans (digitMul_units h a b posA posB)
    have ex := (congrMonus prod (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
    have first := readA.eqTrans ((congrMul u (.eqRefl _)).eqTrans (one_mul _))
    have second := readB.eqTrans ((congrMul u (.eqRefl _)).eqTrans (one_mul _))
    have leftScaled := (readProd.eqTrans ((congrMul u (.eqRefl _)).eqTrans (one_mul _))).eqTrans
      (congrSucc (congrMul ex (.eqRefl v)))
    have rightScaled := right.eqTrans ((digitMul_units H _ _ (successor_bit first) (successor_bit second)).eqTrans
      (congrSucc (congrAp2 remF
        (congrAdd ((congrMonus first (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _)))
          ((congrMonus second (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _)))) (.eqRefl _))))
    have same := (rem_scale h v (x+y) (AnalyticNumberTheory.Order.phi_pos hq) scale.andE₁).eqSymm.eqTrans
      (congrAp2 remF (add_mul x y v) scale.andE₂.eqSymm)
    exact leftScaled.eqTrans ((congrSucc same).eqTrans rightScaled.eqSymm)
  · have u := eqb_of_ne nonunit
    have first := readA.eqTrans (mul_eq_zero_of_left u)
    have z := readProd.eqTrans (mul_eq_zero_of_left u)
    exact z.eqTrans (right.eqTrans (digit_product_zero_left H _ _ (zero_bit first))).eqSymm

/-- The native changed-level operation preserves the raw product of two
source packets with the prescribed unit support. -/
theorem lift_code_product (q Q A B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (divides : Γ ⊢[PRAAx] dvd q Q) (hA : Γ ⊢[PRAAx] laws q A) (hB : Γ ⊢[PRAAx] laws q B) :
    Γ ⊢[PRAAx] liftCode q Q (rawProduct q A B) ≐ rawProduct Q (liftCode q Q A) (liftCode q Q B) := by
  refine raw_ext Q _ _ (liftRaw_bounded _ _ _ (digit_bounds q Q _ hq hQ divides))
    (raw_product_bound Q _ _ hQ) ?_
  ipra_enter [hr] with [hq, hQ, divides, hA, hB] using
    [subst_liftCode, subst_rawProduct, subst_totientT, subst_laws]
  exact product_lift_at (Syn.shift q) (Syn.shift Q) (Syn.shift A) (Syn.shift B) (var 0) hq hQ divides hA hB hr

#print axioms lift_code_at
#print axioms lift_code_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRawProduct
