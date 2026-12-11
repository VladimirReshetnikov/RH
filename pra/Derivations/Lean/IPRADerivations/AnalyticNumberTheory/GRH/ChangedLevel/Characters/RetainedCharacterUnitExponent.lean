import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity

/-! The exact original retained digits on units, written as exponents in
the additive cyclic group of the totient order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterUnitExponent

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (cop_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open ChangedLevelExponentPacketValidity (source_support_at source_product_at digitMul_units)
open GeneratedExponentTables (count rawAt subst_count subst_rawAt retained_validity)
open RawCharacterVerifier (nonzeroT)
open RawExponentTableProgram (rawDigit totientT subst_rawDigit subst_totientT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digit (Q o a : PTm n) : PTm n := rawDigit (rawAt Q o) (totientT Q) (rem a Q)
ipra_subst digit [rem, subst_ap2, subst_rawDigit, subst_totientT, subst_rawAt]

def exponent (Q o a : PTm n) : PTm n := monus (digit Q o a) one
ipra_subst exponent [subst_digit]

theorem digit_residue (Q o a b : PTm n) (h : Γ ⊢[PRAAx] rem a Q ≐ rem b Q) :
    Γ ⊢[PRAAx] digit Q o a ≐ digit Q o b := by
  change Γ ⊢[PRAAx] rawDigit (rawAt Q o) (totientT Q) (rem a Q) ≐
    rawDigit (rawAt Q o) (totientT Q) (rem b Q)
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl (rawAt Q o), .eqRefl (totientT Q), h] using [subst_rawDigit]

theorem exponent_residue (Q o a b : PTm n) (h : Γ ⊢[PRAAx] rem a Q ≐ rem b Q) :
    Γ ⊢[PRAAx] exponent Q o a ≐ exponent Q o b :=
  congrMonus (digit_residue Q o a b h) (.eqRefl _)

theorem exponent_reduce (Q o a : PTm n) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] exponent Q o (rem a Q) ≐ exponent Q o a :=
  exponent_residue Q o (rem a Q) a (Division.rem_idempotent hQ)

theorem exponent_congr (Q o : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] exponent Q o a ≐ exponent Q o b :=
  exponent_residue Q o a b (congrAp2 remF h (.eqRefl Q))

theorem exponent_one (Q o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count Q)) :
    Γ ⊢[PRAAx] exponent Q o one ≐ zero :=
  (congrMonus (retained_validity Q o ho).andE₁ (.eqRefl _)).eqTrans (monus_self one)

theorem unit_bit (Q o a : PTm n) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (ho : Γ ⊢[PRAAx] lt o (count Q)) (ha : Γ ⊢[PRAAx] gcd a Q ≐ one) :
    Γ ⊢[PRAAx] nonzeroT (digit Q o a) ≐ one :=
  (source_support_at Q o (rem a Q) ho (rem_lt' hQ a)).eqTrans
    (eqb_of_eq ((gcd_rem hQ a).eqTrans ha))

theorem unit_digit (Q o a : PTm n) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (ho : Γ ⊢[PRAAx] lt o (count Q)) (ha : Γ ⊢[PRAAx] gcd a Q ≐ one) :
    Γ ⊢[PRAAx] digit Q o a ≐ succ (exponent Q o a) := by
  let t := digit Q o a
  have bit := unit_bit Q o a hQ ho ha
  have nonzero : Γ ⊢[PRAAx] neg (t ≐ zero) := by
    ipra_enter [hz] with [bit]
    have hb : (t ≐ zero) :: Γ ⊢[PRAAx] nonzeroT t ≐ zero :=
      (congrMonus (.eqRefl one) (eqb_of_eq hz)).eqTrans (monus_self one)
    exact succ_ne_zero (a := zero) (bit.eqSymm.eqTrans hb)
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_ne_zero nonzero)
  exact pos.eqTrans (congrSucc ((congrMonus pos (.eqRefl one)).eqTrans
    ((succ_monus_succ _ _).eqTrans (monus_zero _)))).eqSymm

theorem exponent_lt (Q o a : PTm n) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (ho : Γ ⊢[PRAAx] lt o (count Q)) (ha : Γ ⊢[PRAAx] gcd a Q ≐ one) :
    Γ ⊢[PRAAx] lt (exponent Q o a) (totientT Q) := by
  have hd : Γ ⊢[PRAAx] lt (digit Q o a) (succ (totientT Q)) :=
    (div_mod_at (x := quo (rawAt Q o) (pw (succ (totientT Q)) (rem a Q)))
      (Common.succ_pos (totientT Q))).andE₂
  exact le_congr (unit_digit Q o a hQ ho ha) (.eqRefl _)
    (Order.le_of_lt_succ hd)

theorem exponent_product (Q o a b : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ha : Γ ⊢[PRAAx] gcd a Q ≐ one) (hb : Γ ⊢[PRAAx] gcd b Q ≐ one) :
    Γ ⊢[PRAAx] exponent Q o (a*b) ≐ rem (exponent Q o a+exponent Q o b) (totientT Q) := by
  let h := totientT Q
  let a' := rem a Q
  let b' := rem b Q
  have reduced : Γ ⊢[PRAAx] rem (a*b) Q ≐ rem (a'*b') Q :=
    rem_mul_congr2 hQ (Division.rem_idempotent hQ).eqSymm (Division.rem_idempotent hQ).eqSymm
  have transported : Γ ⊢[PRAAx] digit Q o (a*b) ≐ rawDigit (rawAt Q o) h (rem (a'*b') Q) := by
    change Γ ⊢[PRAAx] rawDigit (rawAt Q o) h (rem (a*b) Q) ≐ _
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (rawAt Q o), .eqRefl h, reduced] using [subst_rawDigit]
  have digits := transported.eqTrans (source_product_at Q o a' b' ho (rem_lt' hQ a) (rem_lt' hQ b))
  have product := digits.eqTrans
    (digitMul_units h (digit Q o a) (digit Q o b) (unit_bit Q o a hQ ho ha) (unit_bit Q o b hQ ho hb))
  exact (congrMonus product (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))

private def powerLaw (Q o a j : PTm n) : Fm PTm n :=
  (gcd (pw a j) Q ≐ one) ⋏ (exponent Q o (pw a j) ≐ rem (exponent Q o a*j) (totientT Q))

private theorem subst_powerLaw {m : ℕ} (σ : Fin n → PTm m) (Q o a j : PTm n) :
    (powerLaw Q o a j).subst σ = powerLaw (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ a) (Syn.subst σ j) := by
  simp only [powerLaw, Fm.subst_and, Fm.subst_eq, subst_gcd', subst_exponent, subst_totientT,
    pw, rem, subst_ap2, PTm.subst_mul, one, PTm.subst_succ, PTm.subst_zero]

/-- The exact exponent on a power of any unit is the corresponding
integer multiple reduced modulo the original totient. -/
theorem exponent_power (Q o a j : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ha : Γ ⊢[PRAAx] gcd a Q ≐ one) :
    Γ ⊢[PRAAx] (gcd (pw a j) Q ≐ one) ⋏
      (exponent Q o (pw a j) ≐ rem (exponent Q o a*j) (totientT Q)) := by
  let sh (t : PTm n) := Syn.shift t
  let Q' := sh Q
  let o' := sh o
  let a' := sh a
  have hQ' := Common.pos_shift hQ
  have ho' : Γ.map Fm.shift ⊢[PRAAx] lt o' (count Q') := by
    simpa only [Q', o', sh, Fm.shift, Syn.shift, subst_count] using Order.shift_lt ho
  have ha' : Γ.map Fm.shift ⊢[PRAAx] gcd a' Q' ≐ one := Gcd.shift_coprime ha
  have all : Γ ⊢[PRAAx] .all (powerLaw Q' o' a' (var 0)) := by
    ipra_qfind (⟨trivial, trivial⟩) [subst_powerLaw]
    · have base : Γ ⊢[PRAAx] powerLaw Q o a zero :=
        .andI ((congrGcd (pw_zero a) (.eqRefl Q)).eqTrans (gcd_one_left Q))
          ((exponent_congr Q o (pw_zero a)).eqTrans ((exponent_one Q o ho).eqTrans
            (((congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _)).eqSymm)))
      simpa only [Q', o', a', sh, Syn.subst_inst_shift] using base
    · let i : PTm (n+1) := var 0
      let H := totientT Q'
      let Δ := powerLaw Q' o' a' i :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] powerLaw Q' o' a' i := Prf.hyp0
      have nextUnit : Δ ⊢[PRAAx] gcd (pw a' (succ i)) Q' ≐ one :=
        (congrGcd (pw_succ a' i) (.eqRefl Q')).eqTrans
          (cop_mul hQ'.wk ih.andE₁ ha'.wk)
      have modPos : Δ ⊢[PRAAx] H ≐ succ (pred H) := phi_pos hQ'.wk
      have remIH := (congrAp2 remF ih.andE₂ (.eqRefl H)).eqTrans (Division.rem_idempotent modPos)
      have nextExp := (exponent_congr Q' o' (pw_succ a' i)).eqTrans
        ((exponent_product Q' o' (pw a' i) a' hQ'.wk ho'.wk ih.andE₁ ha'.wk).eqTrans
          ((rem_add_congr modPos remIH (.eqRefl _)).eqTrans
            (congrAp2 remF (mul_succ (exponent Q' o' a') i).eqSymm (.eqRefl H))))
      have step : Δ ⊢[PRAAx] powerLaw Q' o' a' (succ i) := .andI nextUnit nextExp
      simpa only [Q', o', a', sh, i, subst_repl_shift] using step
  change Γ ⊢[PRAAx] powerLaw Q o a j
  simpa only [Q', o', a', sh, subst_powerLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE j

#print axioms exponent_product
#print axioms exponent_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterUnitExponent
