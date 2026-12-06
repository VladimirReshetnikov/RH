import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawProduct
import IPRADerivations.Core.BinderTactics

/-! The separately included principal character has a literal radix
code with the same width, order, and verifier laws as retained rows. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPrincipalCode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open RawExponentTableProgram (rawDigit rawBound totientT subst_totientT)
open RawCharacterVerifier (identitySyntax supportSyntax productSyntax nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (digitMul_zero_right)
open RetainedCharacterDigitProduct (digit_product_congr digit_product_one digit_product_zero_left zero_bit successor_bit)
open RetainedCharacterRawProduct (laws)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def principalBody : PTm 2 := eqb (gcd (var 0) (var 1)) one

/-- The principal code consists exactly of the original unit indicators. -/
def principalRaw (q : PTm n) : PTm n := packed principalBody q q (succ (totientT q))

ipra_subst principalRaw [subst_packed,subst_totientT]

private theorem principal_body_at (q r : PTm n) : inst2 principalBody r q = eqb (gcd r q) one := by
  simp only [principalBody,inst2,subst_eqb,subst_gcd',PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem principal_bounds (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      lt (inst2 principalBody (var 0) (Syn.shift q)) (Syn.shift (succ (totientT q)))) := by
  ipra_enter [_hr] with [hq] using [principal_body_at, subst_totientT]
  have pos := le_congr (.eqRefl one) (phi_pos hq).eqSymm (Common.succ_le_succ (zero_le _))
  exact Common.lt_succ_of_le (le_trans (Common.eqb_le_one _ _) pos)

theorem principal_bound (q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] lt (principalRaw q) (rawBound q (totientT q)) :=
  packed_lt _ _ _ _ (principal_bounds q hq)

theorem principal_digit (q r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] rawDigit (principalRaw q) (totientT q) r ≐ eqb (gcd r q) one := by
  simpa only [principal_body_at,rawDigit,principalRaw] using packed_digit principalBody q q (succ (totientT q)) r (principal_bounds q hq) hr

private abbrev digit (q r : PTm n) : PTm n := rawDigit (principalRaw q) (totientT q) r

private theorem principal_support (q r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] nonzeroT (digit q r) ≐ eqb (gcd r q) one := by
  have d := principal_digit q r hq hr
  refine .orE (Common.eqb_zero_or_one (gcd r q) one) ?_ ?_
  · exact (zero_bit (d.wk.eqTrans Prf.hyp0)).eqTrans (Prf.eqSymm Prf.hyp0)
  · exact (successor_bit (d.wk.eqTrans Prf.hyp0)).eqTrans (Prf.eqSymm Prf.hyp0)

private theorem principal_negative_digit (q r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hr : Γ ⊢[PRAAx] lt r q) (hn : Γ ⊢[PRAAx] neg (gcd r q ≐ one)) :
    Γ ⊢[PRAAx] digit q r ≐ zero := (principal_digit q r hq hr).eqTrans (eqb_of_ne hn)

private theorem principal_product (q r s : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q) :
    Γ ⊢[PRAAx] digit q (rem (r*s) q) ≐ digitMulT (totientT q) (digit q r) (digit q s) := by
  let m := totientT q
  let pos := Common.pos_of_two_le hq
  let v := rem (r*s) q
  have hv := rem_lt' pos (r*s)
  refine .orE (eq_or_ne (gcd s q) one) ?_ ?_
  · ipra_branch us with [hq, pos, hr, hs, hv]
    refine .orE (eq_or_ne (gcd r q) one) ?_ ?_
    · ipra_branch ur with [hq, pos, hr, hs, hv, us]
      have prod := Euler.cop_rem hq (Euler.cop_mul hq ur us)
      have da := (principal_digit q r pos hr).eqTrans (eqb_of_eq ur)
      have db := (principal_digit q s pos hs).eqTrans (eqb_of_eq us)
      exact ((principal_digit q v pos hv).eqTrans (eqb_of_eq prod)).eqTrans
        ((digit_product_congr m da db).eqTrans (digit_product_one m)).eqSymm
    · ipra_branch nr with [hq, pos, hr, hv]
      have nv : _ ⊢[PRAAx] neg (gcd v q ≐ one) := .impI (.impE nr.wk (Euler.cop_of_mul hq.wk
        ((congrGcd (mul_comm s r) (.eqRefl q)).eqTrans (Euler.cop_of_rem hq.wk Prf.hyp0))))
      exact (principal_negative_digit q v pos hv nv).eqTrans
        (digit_product_zero_left m (digit q r) (digit q s)
          (zero_bit (principal_negative_digit q r pos hr nr))).eqSymm
  · ipra_branch ns with [hq, pos, hs, hv]
    have nv : _ ⊢[PRAAx] neg (gcd v q ≐ one) := .impI (.impE ns.wk (Euler.cop_of_mul hq.wk (Euler.cop_of_rem hq.wk Prf.hyp0)))
    exact (principal_negative_digit q v pos hv nv).eqTrans
      (digitMul_zero_right m (digit q r) (digit q s)
        (zero_bit (principal_negative_digit q s pos hs ns))).eqSymm

theorem principal_laws (q : PTm n) (hq : Γ ⊢[PRAAx] le two q) : Γ ⊢[PRAAx] laws q (principalRaw q) := by
  let A := principalRaw q
  let pos := Common.pos_of_two_le hq
  have atOne : Γ ⊢[PRAAx] formula (identitySyntax A q (totientT q)) :=
    (principal_digit q (rem one q) pos (rem_lt' pos one)).eqTrans (eqb_of_eq (Euler.cop_rem hq
      (LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue.gcd_one_left q)))
  have support : Γ ⊢[PRAAx] formula (.all q (supportSyntax A q (totientT q))) := by
    ipra_enter [hr] with [pos] using [formula, supportSyntax, A, subst_principalRaw, subst_totientT, digit]
    exact principal_support _ _ pos hr
  have mult : Γ ⊢[PRAAx] formula (.all q (.all (Syn.shift q) (productSyntax A q (totientT q)))) := by
    ipra_enter [hr, hs] with [hq] using [formula, productSyntax, A, subst_principalRaw, subst_totientT, digit]
    exact principal_product _ _ _ hq hr hs
  exact .andI atOne (.andI support mult)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPrincipalCode
