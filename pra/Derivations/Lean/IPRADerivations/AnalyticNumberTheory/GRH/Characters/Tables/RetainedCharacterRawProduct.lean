import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Core.BinderTactics

/-! The product of two literal character codes has the three common
verifier laws. The product can be the principal character. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterRawProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula formula_subst)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open GeneratedExponentTables (count rawAt retained_validity)
open RawExponentTableProgram (totientT rawBound rawDigit subst_rawDigit subst_totientT)
open RawCharacterVerifier (nonzeroT digitMulT identitySyntax supportSyntax productSyntax)
open ChangedLevelExponentPacketValidity (digitMul_zero_right)
open RetainedCharacterDigitProduct (subst_nonzeroT subst_digitMulT zero_bit digit_product_zero_left
  digit_product_congr unit_product_bit digit_product_bound digit_product_interchange digit_product_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def lawsSyntax (q A : PTm n) : BFm n :=
  .and (identitySyntax A q (totientT q)) (.and (.all q (supportSyntax A q (totientT q)))
    (.all q (.all (Syn.shift q) (productSyntax A q (totientT q)))))

/-- The three raw verifier laws shared by principal and nonprincipal characters. -/
def laws (q A : PTm n) : Fm PTm n := formula (lawsSyntax q A)

theorem subst_laws {k : ℕ} (σ : Fin n → PTm k) (q A : PTm n) :
    (laws q A).subst σ = laws (Syn.subst σ q) (Syn.subst σ A) := by
  unfold laws
  rw [← formula_subst]
  have h₁ : Syn.up (Syn.up σ) (1 : Fin (n+1+1)) = var 1 := rfl
  simp only [lawsSyntax,identitySyntax,supportSyntax,productSyntax,BFm.subst,
    subst_rawDigit,subst_totientT,subst_digitMulT,subst_nonzeroT,subst_ap2,subst_eqb,
    subst_gcd',PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.up_zero,h₁,subst_up_shift']

private abbrev digit (q A i : PTm n) : PTm n := rawDigit A (totientT q) i

theorem retained_laws (q o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) : Γ ⊢[PRAAx] laws q (rawAt q o) :=
  let v := retained_validity q o ho
  .andI v.andE₁ (.andI v.andE₂.andE₁ v.andE₂.andE₂.andE₁)

theorem identity_at (q A : PTm n) (h : Γ ⊢[PRAAx] laws q A) :
    Γ ⊢[PRAAx] digit q A (rem one q) ≐ one := h.andE₁

theorem support_at (q A r : PTm n) (h : Γ ⊢[PRAAx] laws q A) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] nonzeroT (digit q A r) ≐ eqb (gcd r q) one := by
  refine .impE ?_ hr
  simpa only [formula, supportSyntax, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rawDigit,
    subst_nonzeroT, subst_gcd', subst_eqb, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero, digit] using h.andE₂.andE₁.allE r

theorem product_at (q A r s : PTm n) (h : Γ ⊢[PRAAx] laws q A)
    (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q) :
    Γ ⊢[PRAAx] digit q A (rem (r*s) q) ≐ digitMulT (totientT q) (digit q A r) (digit q A s) := by
  have hp : Γ ⊢[PRAAx] formula (.all q (.all (Syn.shift q) (productSyntax A q (totientT q)))) := h.andE₂.andE₂
  have p := hp.allE r
  simp only [formula,productSyntax,Fm.subst_imp,Fm.subst_all,Fm.subst_eq,subst_lt,subst_rawDigit,
    subst_digitMulT,subst_ap2,PTm.subst_mul,Syn.subst_var,Syn.inst_zero,Syn.up_zero,Syn.up_one,
    subst_up_shift',Syn.subst_inst_shift] at p
  have p' := (Prf.impE p hr).allE s
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_rawDigit,subst_digitMulT,subst_ap2,
    PTm.subst_mul,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at p'
  exact .impE p' hs

private def productData (q A B : PTm n) : PTm n := pairT q (pairT A B)

private def productBody : PTm 2 :=
  let q := fstT (var 1)
  let A := fstT (sndT (var 1))
  let B := sndT (sndT (var 1))
  digitMulT (totientT q) (digit q A (var 0)) (digit q B (var 0))

private theorem product_body_at (q A B r : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody r (productData q A B) ≐ digitMulT (totientT q) (digit q A r) (digit q B r) := by
  let x := productData q A B
  have qr : Γ ⊢[PRAAx] fstT x ≐ q := fst_pair _ _
  have dr : Γ ⊢[PRAAx] sndT x ≐ pairT A B := snd_pair _ _
  simp only [productBody,digit,inst2,subst_digitMulT,subst_rawDigit,subst_totientT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (digitMulT (totientT (var 0)) (digit (var 0) (var 1) (var 3))
    (digit (var 0) (var 2) (var 3)) : PTm 4)
    with [qr,(congrFst dr).eqTrans (fst_pair _ _),(congrSnd dr).eqTrans (snd_pair _ _),.eqRefl r]
    using [digit,subst_digitMulT,subst_totientT,subst_rawDigit]

/-- Pointwise digit product in the original retained radix encoding. -/
def rawProduct (q A B : PTm n) : PTm n := packed productBody q (productData q A B) (succ (totientT q))

ipra_subst rawProduct [subst_packed,productData,subst_pairT,subst_totientT]

private theorem product_bounds (q A B : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      lt (inst2 productBody (var 0) (Syn.shift (productData q A B))) (Syn.shift (succ (totientT q)))) := by
  ipra_enter [_hr] with [hq] using [productData, subst_pairT, PTm.subst_succ, subst_totientT]
  exact lt_congr (product_body_at _ _ _ (var 0)).eqSymm (.eqRefl _)
    (digit_product_bound (totientT _) _ _ (phi_pos hq))

theorem raw_product_bound (q A B : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] lt (rawProduct q A B) (rawBound q (totientT q)) :=
  packed_lt _ _ _ _ (product_bounds q A B hq)

theorem raw_product_digit (q A B r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] digit q (rawProduct q A B) r ≐ digitMulT (totientT q) (digit q A r) (digit q B r) :=
  (packed_digit productBody q _ _ r (product_bounds q A B hq) hr).eqTrans (product_body_at q A B r)

private theorem lift_bit {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] nonzeroT a ≐ nonzeroT b :=
  congrMonus (.eqRefl one) (Common.congrEqb h (.eqRefl zero))

private theorem product_digit_zero (q A B r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hA : Γ ⊢[PRAAx] laws q A) (hr : Γ ⊢[PRAAx] lt r q) (h : Γ ⊢[PRAAx] neg (gcd r q ≐ one)) :
    Γ ⊢[PRAAx] digit q (rawProduct q A B) r ≐ zero :=
  (raw_product_digit q A B r hq hr).eqTrans (digit_product_zero_left (totientT q) _ _
    ((support_at q A r hA hr).eqTrans (eqb_of_ne h)))

private theorem product_support (q A B r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hA : Γ ⊢[PRAAx] laws q A) (hB : Γ ⊢[PRAAx] laws q B) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] nonzeroT (digit q (rawProduct q A B) r) ≐ eqb (gcd r q) one := by
  refine .orE (eq_or_ne (gcd r q) one) ?_ ?_
  · have e := eqb_of_eq (Γ := (gcd r q ≐ one) :: Γ) Prf.hyp0
    have bitA := (support_at q A r hA.wk hr.wk).eqTrans e
    have bitB := (support_at q B r hB.wk hr.wk).eqTrans e
    exact (lift_bit (raw_product_digit q A B r hq.wk hr.wk)).eqTrans
      ((unit_product_bit (totientT q) _ _ bitA bitB).eqTrans e.eqSymm)
  · exact (zero_bit (product_digit_zero q A B r hq.wk hA.wk hr.wk Prf.hyp0)).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

private theorem product_units_at (q A B r s : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hA : Γ ⊢[PRAAx] laws q A) (hB : Γ ⊢[PRAAx] laws q B)
    (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q)
    (ur : Γ ⊢[PRAAx] gcd r q ≐ one) (us : Γ ⊢[PRAAx] gcd s q ≐ one) :
    Γ ⊢[PRAAx] digit q (rawProduct q A B) (rem (r*s) q) ≐
      digitMulT (totientT q) (digit q (rawProduct q A B) r) (digit q (rawProduct q A B) s) := by
  let m := totientT q
  have ar := (support_at q A r hA hr).eqTrans (eqb_of_eq ur)
  have as' := (support_at q A s hA hs).eqTrans (eqb_of_eq us)
  have br := (support_at q B r hB hr).eqTrans (eqb_of_eq ur)
  have bs := (support_at q B s hB hs).eqTrans (eqb_of_eq us)
  exact (raw_product_digit q A B (rem (r*s) q) hq (rem_lt' hq (r*s))).eqTrans
    ((digit_product_congr m (product_at q A r s hA hr hs) (product_at q B r s hB hr hs)).eqTrans
      ((digit_product_interchange m _ _ _ _ (phi_pos hq) ar as' br bs).eqTrans
        (digit_product_congr m (raw_product_digit q A B r hq hr).eqSymm (raw_product_digit q A B s hq hs).eqSymm)))

private theorem product_multiplicative_at (q A B r s : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hA : Γ ⊢[PRAAx] laws q A) (hB : Γ ⊢[PRAAx] laws q B)
    (hr : Γ ⊢[PRAAx] lt r q) (hs : Γ ⊢[PRAAx] lt s q) :
    Γ ⊢[PRAAx] digit q (rawProduct q A B) (rem (r*s) q) ≐
      digitMulT (totientT q) (digit q (rawProduct q A B) r) (digit q (rawProduct q A B) s) := by
  let m := totientT q
  let P := rawProduct q A B
  let v := rem (r*s) q
  have pos := Common.pos_of_two_le hq
  have hv := rem_lt' pos (r*s)
  refine .orE (eq_or_ne (gcd s q) one) ?_ ?_
  · ipra_branch us with [hq, hA, hB, pos, hr, hs, hv]
    refine .orE (eq_or_ne (gcd r q) one) ?_ ?_
    · exact product_units_at q A B r s pos.wk hA.wk hB.wk hr.wk hs.wk Prf.hyp0 us.wk
    · ipra_branch nr with [hq, hA, pos, hr, hv]
      have nv : _ ⊢[PRAAx] neg (gcd v q ≐ one) := .impI (.impE nr.wk (Euler.cop_of_mul hq.wk
        ((congrGcd (mul_comm s r) (.eqRefl q)).eqTrans (Euler.cop_of_rem hq.wk Prf.hyp0))))
      exact (product_digit_zero q A B v pos hA hv nv).eqTrans
        (digit_product_zero_left m (digit q P r) (digit q P s)
          (zero_bit (product_digit_zero q A B r pos hA hr nr))).eqSymm
  · ipra_branch ns with [hq, hA, pos, hr, hs, hv]
    have nv : _ ⊢[PRAAx] neg (gcd v q ≐ one) := .impI (.impE ns.wk (Euler.cop_of_mul hq.wk (Euler.cop_of_rem hq.wk Prf.hyp0)))
    have sz := product_digit_zero q A B s pos hA hs ns
    exact (product_digit_zero q A B v pos hA hv nv).eqTrans
      (digitMul_zero_right m (digit q P r) (digit q P s) (zero_bit sz)).eqSymm

/-- Two codes satisfying the actual common verifier laws have a
bounded literal product satisfying those same laws. -/
theorem raw_product_laws (q A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hA : Γ ⊢[PRAAx] laws q A) (hB : Γ ⊢[PRAAx] laws q B) :
    Γ ⊢[PRAAx] laws q (rawProduct q A B) := by
  let P := rawProduct q A B
  let pos := Common.pos_of_two_le hq
  have atOne : Γ ⊢[PRAAx] formula (identitySyntax P q (totientT q)) :=
    (raw_product_digit q A B (rem one q) pos (rem_lt' pos one)).eqTrans
      ((digit_product_congr (totientT q) (identity_at q A hA) (identity_at q B hB)).eqTrans (digit_product_one _))
  have support : Γ ⊢[PRAAx] formula (.all q (supportSyntax P q (totientT q))) := by
    ipra_enter [hr] with [hq, hA, hB] using [formula, supportSyntax, P, subst_laws, subst_rawProduct, subst_totientT, digit]
    exact product_support _ _ _ _ (Common.pos_of_two_le hq) hA hB hr
  have mult : Γ ⊢[PRAAx] formula (.all q (.all (Syn.shift q) (productSyntax P q (totientT q)))) := by
    ipra_enter [hr, hs] with [hq, hA, hB] using [formula, productSyntax, P, subst_laws, subst_rawProduct, subst_totientT, digit]
    exact product_multiplicative_at _ _ _ _ _ hq hA hB hr hs
  exact .andI atOne (.andI support mult)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterRawProduct
