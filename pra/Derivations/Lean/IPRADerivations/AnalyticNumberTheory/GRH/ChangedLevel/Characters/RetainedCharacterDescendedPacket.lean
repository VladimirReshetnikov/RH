import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterDescendedDigits

/-! Pack the descended digits and verify the original retained character
predicate at the smaller modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDescendedPacket

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula BFm)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_digit packed_lt)
open ChangedLevelExponentPacketValidity
  (digitMul_units digitMul_zero_left digitMul_zero_right source_support_at)
open ChangedLevelUnitProducts (unit_rem_product unit_project)
open GeneratedExponentTables
  (count subst_count rawAt subst_rawAt retained_validity retention retention_reflects indexOfRaw indexOfRaw_lookup)
open RawCharacterVerifier (validitySyntax identitySyntax supportSyntax productSyntax nonprincipalSyntax nonzeroT digitMulT)
open RawExponentTableProgram (totientT rawDigit rawBound subst_totientT subst_rawDigit)
open RetainedCharacterReductionKernel (kernelTrivial subst_kernelTrivial)
open RetainedCharacterDescendedDigits (lowerDigit lowerExponent subst_lowerDigit lower_digit_unit lower_digit_nonunit
  lower_digit_bound lower_digit_identity lower_exponent_recovers lower_exponent_product)
open RetainedCharacterUnitExponent (digit exponent unit_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def data (Q o m : PTm n) : PTm n := pairT Q (pairT o m)
ipra_subst data

private def body : PTm 2 :=
  lowerDigit (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def lowerRaw (Q o m : PTm n) : PTm n := packed body m (data Q o m) (succ (totientT m))
ipra_subst lowerRaw [subst_packed, subst_data, subst_totientT]

private theorem body_at (Q o m r : PTm n) :
    Γ ⊢[PRAAx] inst2 body r (data Q o m) ≐ lowerDigit Q o m r := by
  let x := data Q o m
  have q : Γ ⊢[PRAAx] fstT x ≐ Q := by ipra_pair_simp using [x, data]
  have i : Γ ⊢[PRAAx] fstT (sndT x) ≐ o := by ipra_pair_simp using [x, data]
  have d : Γ ⊢[PRAAx] sndT (sndT x) ≐ m := by ipra_pair_simp using [x, data]
  change Γ ⊢[PRAAx] inst2 body r x ≐ _
  simp only [body, inst2, subst_lowerDigit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (lowerDigit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [q, i, d, .eqRefl r] using [subst_lowerDigit]

private theorem nonzero_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] nonzeroT a ≐ nonzeroT b :=
  congrMonus (.eqRefl _) (Common.congrEqb h (.eqRefl _))

private theorem nonzero_of_pos (a : PTm n) (ha : Γ ⊢[PRAAx] lt zero a) :
    Γ ⊢[PRAAx] nonzeroT a ≐ one := by
  have hn : Γ ⊢[PRAAx] neg (a ≐ zero) := by
    ipra_enter [hz] with [ha]
    exact lt_irrefl zero _ (lt_congr (.eqRefl zero) hz ha)
  exact (congrMonus (.eqRefl one) (eqb_of_ne hn)).eqTrans (monus_zero one)

private theorem nonzero_at_zero : Γ ⊢[PRAAx] nonzeroT (zero : PTm n) ≐ zero :=
  (congrMonus (.eqRefl one) (eqb_of_eq (.eqRefl zero))).eqTrans (monus_self one)

private theorem lower_support_at (Q o m r : PTm n) :
    Γ ⊢[PRAAx] nonzeroT (lowerDigit Q o m r) ≐ eqb (gcd r m) one := by
  refine .orE (eq_or_ne (gcd r m) one) ?_ ?_
  · ipra_branch hu
    exact (nonzero_congr (lower_digit_unit Q o m r hu)).eqTrans
      ((nonzero_of_pos _ (zero_lt_succ _)).eqTrans (eqb_of_eq hu).eqSymm)
  · ipra_branch hu
    exact (nonzero_congr (lower_digit_nonunit Q o m r hu)).eqTrans
      (nonzero_at_zero.eqTrans (eqb_of_ne hu).eqSymm)

section Descent

variable {Q o m : PTm n}
variable (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
  (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
  (ht : Γ ⊢[PRAAx] kernelTrivial Q o m)

include hQ hm hmQ ho ht

private theorem body_bounded :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      lt (inst2 body (var 0) (Syn.shift (data Q o m))) (Syn.shift (succ (totientT m)))) := by
  ipra_enter [hr] with [hQ, hm, hmQ, ho, ht] using [subst_data, subst_totientT, subst_count, subst_kernelTrivial]
  let sh (r : PTm n) := Syn.shift r
  exact lt_congr (body_at (sh Q) (sh o) (sh m) (var 0)).eqSymm (.eqRefl _)
    (lower_digit_bound (sh Q) (sh o) (sh m) (var 0) hQ hm hmQ ho ht hr)

theorem lower_raw_bound : Γ ⊢[PRAAx] lt (lowerRaw Q o m) (rawBound m (totientT m)) :=
  packed_lt body m _ _ (body_bounded hQ hm hmQ ho ht)

theorem lower_raw_digit (r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] rawDigit (lowerRaw Q o m) (totientT m) r ≐ lowerDigit Q o m r :=
  (packed_digit body m _ _ r (body_bounded hQ hm hmQ ho ht) hr).eqTrans (body_at Q o m r)

private theorem raw_support_at (r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] nonzeroT (rawDigit (lowerRaw Q o m) (totientT m) r) ≐ eqb (gcd r m) one :=
  (nonzero_congr (lower_raw_digit hQ hm hmQ ho ht r hr)).eqTrans (lower_support_at Q o m r)

private theorem raw_product_at (r s : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) :
    let f := rawDigit (lowerRaw Q o m) (totientT m)
    Γ ⊢[PRAAx] f (rem (r*s) m) ≐ digitMulT (totientT m) (f r) (f s) := by
  intro f
  let t := rem (r*s) m
  let L := lowerDigit Q o m
  let h := totientT m
  have productUnit := unit_rem_product r s hm
  have left := lower_raw_digit hQ hm hmQ ho ht t (rem_lt' hm (r*s))
  have readR := lower_raw_digit hQ hm hmQ ho ht r hr
  have readS := lower_raw_digit hQ hm hmQ ho ht s hs
  have rb := raw_support_at hQ hm hmQ ho ht r hr
  have sb := raw_support_at hQ hm hmQ ho ht s hs
  refine .orE (eq_or_ne (gcd r m) one) ?_ ?_
  · ipra_branch hu with [hQ, hm, hmQ, ho, ht, hr, hs, left, readR, readS, rb, sb, productUnit]
    refine .orE (eq_or_ne (gcd s m) one) ?_ ?_
    · ipra_branch hv with [hQ, hm, hmQ, ho, ht, hr, hs, hu, left, readR, readS, rb, sb, productUnit]
      have up := productUnit.andE₂.impE (.andI hu hv)
      have ltExp := lower_exponent_product Q o m r s hQ hm hmQ ho ht hr hs hu hv
      have rd := readR.eqTrans (lower_digit_unit Q o m r hu)
      have sd := readS.eqTrans (lower_digit_unit Q o m s hv)
      have tail := digitMul_units h (f r) (f s) (rb.eqTrans (eqb_of_eq hu)) (sb.eqTrans (eqb_of_eq hv))
      have remEq := congrAp2 remF
        (congrAdd ((congrMonus rd (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _)))
          ((congrMonus sd (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _)))) (.eqRefl h)
      exact left.eqTrans ((lower_digit_unit Q o m t up).eqTrans
        ((congrSucc (ltExp.eqTrans remEq.eqSymm)).eqTrans tail.eqSymm))
    · ipra_branch hv with [left, sb, productUnit]
      have nt : neg (gcd s m ≐ one) :: (gcd r m ≐ one) :: Γ ⊢[PRAAx] neg (gcd t m ≐ one) := by
        ipra_enter [hh] with [productUnit, hv]
        exact hv.impE (productUnit.andE₁.impE hh).andE₂
      exact (left.eqTrans (lower_digit_nonunit Q o m t nt)).eqTrans
        (digitMul_zero_right h (f r) (f s) (sb.eqTrans (eqb_of_ne hv))).eqSymm
  · ipra_branch hu with [left, rb, productUnit]
    have nt : neg (gcd r m ≐ one) :: Γ ⊢[PRAAx] neg (gcd t m ≐ one) := by
      ipra_enter [hh] with [productUnit, hu]
      exact hu.impE (productUnit.andE₁.impE hh).andE₁
    exact (left.eqTrans (lower_digit_nonunit Q o m t nt)).eqTrans
      (digitMul_zero_left h (f r) (f s) (rb.eqTrans (eqb_of_ne hu))).eqSymm

private theorem lower_nonprincipal_at (a : PTm n) (ha : Γ ⊢[PRAAx] lt a Q)
    (hn : Γ ⊢[PRAAx] lt one (rawDigit (rawAt Q o) (totientT Q) a)) :
    Γ ⊢[PRAAx] lt one (rawDigit (lowerRaw Q o m) (totientT m) (rem a m)) := by
  let r := rem a m
  let k := quo (totientT Q) (totientT m)
  let e := lowerExponent Q o m r
  let original := rawDigit (rawAt Q o) (totientT Q) a
  have pos := lt_of_le_of_lt (zero_le one) hn
  have unit := Common.eq_of_eqb ((source_support_at Q o a ho ha).eqSymm.eqTrans (nonzero_of_pos original pos))
  have read : Γ ⊢[PRAAx] digit Q o a ≐ original := by
    change Γ ⊢[PRAAx] rawDigit (rawAt Q o) (totientT Q) (rem a Q) ≐ _
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (rawAt Q o), .eqRefl (totientT Q), rem_small hQ ha] using [subst_rawDigit]
  have exactOriginal := read.eqSymm.eqTrans (unit_digit Q o a hQ ho unit)
  have recovered := lower_exponent_recovers Q o m a hQ hm hmQ ho ht unit
  have he : Γ ⊢[PRAAx] neg (e ≐ zero) := by
    ipra_enter [hz] with [recovered, exactOriginal, hn]
    have oneRead := exactOriginal.eqTrans (congrSucc (recovered.eqSymm.eqTrans (mul_eq_zero_of_right hz)))
    exact lt_irrefl one _ (lt_congr (.eqRefl one) oneRead hn)
  have lower := (lower_raw_digit hQ hm hmQ ho ht r (rem_lt' hm a)).eqTrans
    (lower_digit_unit Q o m r (unit_project hm hmQ unit))
  exact lt_congr (.eqRefl one) lower.eqSymm (Order.succ_le_succ (OrderTactics.one_le_of_ne_zero he))

private theorem raw_identity :
    Γ ⊢[PRAAx] formula (identitySyntax (lowerRaw Q o m) m (totientT m)) :=
  (lower_raw_digit hQ hm hmQ ho ht (rem one m) (rem_lt' hm one)).eqTrans
    (lower_digit_identity Q o m hQ hm hmQ ho ht)

private theorem raw_support :
    Γ ⊢[PRAAx] formula (.all m (supportSyntax (lowerRaw Q o m) m (totientT m))) := by
  ipra_enter_only [hr] with [hQ, hm, hmQ, ho, ht] using [subst_count, subst_kernelTrivial, rem, subst_ap2]
  let sh (r : PTm n) := Syn.shift r
  simpa only [formula, supportSyntax, sh, Syn.shift, subst_lowerRaw, subst_totientT] using
    raw_support_at hQ hm hmQ ho ht (var 0) hr

private theorem raw_product :
    Γ ⊢[PRAAx] formula (.all m (.all (Syn.shift m) (productSyntax (lowerRaw Q o m) m (totientT m)))) := by
  ipra_enter_only [hr] with [hQ, hm, hmQ, ho, ht] using [subst_count, subst_kernelTrivial, rem, subst_ap2]
  ipra_enter_only [hs] with [hQ, hm, hmQ, ho, ht, hr] using [subst_count, subst_kernelTrivial, rem, subst_ap2]
  simpa only [formula, productSyntax, Syn.shift, subst_lowerRaw, subst_totientT] using
    raw_product_at hQ hm hmQ ho ht (var 1) (var 0) hr hs

private def hasNonprincipal (raw m : PTm n) : Fm PTm n := formula (.ex m (nonprincipalSyntax raw (totientT m)))

omit hQ hm hmQ ho ht in
private theorem nonprincipal_intro (a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hn : Γ ⊢[PRAAx] lt one (rawDigit (lowerRaw Q o m) (totientT m) a)) :
    Γ ⊢[PRAAx] hasNonprincipal (lowerRaw Q o m) m := by
  refine .exI a ?_
  simpa only [nonprincipalSyntax, formula, BFm.lt, BFm.le, Fm.subst_and, subst_lt, Fm.subst_eq,
    PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subst_rawDigit,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero, lt, le] using Prf.andI ha hn

private theorem raw_nonprincipal :
    Γ ⊢[PRAAx] hasNonprincipal (lowerRaw Q o m) m := by
  have source : Γ ⊢[PRAAx] hasNonprincipal (rawAt Q o) Q :=
    (retained_validity Q o ho).andE₂.andE₂.andE₂
  refine .exE source ?_
  ipra_wk [hQ, hm, hmQ, ho, ht] using [subst_count, subst_kernelTrivial, rem, subst_ap2]
  let sh (r : PTm n) := Syn.shift r
  let hyp := lt (var 0) (sh Q) ⋏ formula (nonprincipalSyntax (rawAt Q o) (totientT Q))
  have ha : hyp :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh Q) := Prf.hyp0.andE₁
  have hn : hyp :: Γ.map Fm.shift ⊢[PRAAx] lt one (rawDigit (rawAt (sh Q) (sh o)) (totientT (sh Q)) (var 0)) := by
    have h : hyp :: Γ.map Fm.shift ⊢[PRAAx] formula (nonprincipalSyntax (rawAt Q o) (totientT Q)) := Prf.hyp0.andE₂
    simpa only [nonprincipalSyntax, formula, BFm.lt, BFm.le, sh, Syn.shift,
      subst_rawAt, subst_totientT, lt, le] using h
  have result := nonprincipal_intro (Q := sh Q) (o := sh o) (rem (var 0) (sh m)) (rem_lt' hm (var 0))
    (lower_nonprincipal_at hQ hm hmQ ho ht (var 0) ha hn)
  simpa only [hasNonprincipal, Fm.shift, sh, Syn.shift, ← LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst,
    BFm.subst, nonprincipalSyntax, BFm.lt, BFm.le, subst_rawDigit, subst_lowerRaw, subst_totientT,
    PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, one, Syn.subst_var, Syn.subst_subst, Syn.up_zero, Syn.up_succ,
    LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift'] using result

/-- The descended code satisfies the original four retention tests. -/
theorem lower_raw_retained :
    Γ ⊢[PRAAx] neg (retention m (lowerRaw Q o m) ≐ zero) :=
  .iffMpr (retention_reflects m (lowerRaw Q o m))
    (.andI (raw_identity hQ hm hmQ ho ht) (.andI (raw_support hQ hm hmQ ho ht)
      (.andI (raw_product hQ hm hmQ ho ht) (raw_nonprincipal hQ hm hmQ ho ht))))

def lowerOrdinal (Q o m : PTm n) : PTm n := indexOfRaw m (lowerRaw Q o m)

theorem lower_ordinal_lookup :
    Γ ⊢[PRAAx] lt (lowerOrdinal Q o m) (count m) ⋏ (rawAt m (lowerOrdinal Q o m) ≐ lowerRaw Q o m) :=
  indexOfRaw_lookup m (lowerRaw Q o m) (lower_raw_bound hQ hm hmQ ho ht) (lower_raw_retained hQ hm hmQ ho ht)

end Descent

#print axioms lower_raw_retained
#print axioms lower_ordinal_lookup

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDescendedPacket
