import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealDescendedProduct
import IPRADerivations.Core.BinderTactics

/-! Pack the characteristic table of the actual descended real character. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealDescendedPacket

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_digit packed_lt subst_packed)
open ChangedLevelExponentPacketValidity (digitMul_congr)
open GeneratedExponentTables (count subst_count indexOfRaw indexOfRaw_lookup rawAt retention_reflects)
open GeneratedRealCharacterDigits (squarePrincipal subst_squarePrincipal)
open GeneratedRealCharacterTable (digit)
open PrimeWindowRealDescendedProduct
  (lowDigit subst_lowDigit digit_bound identity_at negative_witness product_at support_at)
open RawCharacterVerifier (digitMulT identitySyntax nonprincipalSyntax nonzeroT productSyntax supportSyntax validitySyntax)
open RawExponentTableProgram (rawBound rawDigit subst_rawDigit totientT subst_totientT)
open RetainedCharacterCycle (unitIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two
private def args (M k o : PTm n) : PTm n := pairT M (pairT k o)
private def row : PTm 2 :=
  lowDigit (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The radix word for the smaller-level generated character. -/
def lowRaw (M k o : PTm n) : PTm n := packed row (M*M) (args M k o) (succ (totientT (M*M)))

ipra_subst lowRaw [args,subst_packed,subst_pairT,PTm.subst_mul,PTm.subst_succ,subst_totientT]

private theorem row_at (M k o r : PTm n) :
    Γ ⊢[PRAAx] inst2 row r (args M k o) ≐ lowDigit M k o r := by
  simp only [row,inst2,subst_lowDigit,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have first : Γ ⊢[PRAAx] fstT (args M k o) ≐ M := fst_pair M (pairT k o)
  have p : Γ ⊢[PRAAx] sndT (args M k o) ≐ pairT k o := snd_pair M (pairT k o)
  ipra_congr (lowDigit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [first, (congrFst p).eqTrans (fst_pair k o), (congrSnd p).eqTrans (snd_pair k o), .eqRefl r]
    using [subst_lowDigit]

private theorem bounded (M k o : PTm n) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (M*M)) ⟶
      lt (inst2 row (var 0) (Syn.shift (args M k o))) (Syn.shift (succ (totientT (M*M))))) := by
  ipra_enter [hr] with [hM] using [args,subst_pairT,subst_totientT,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
  exact lt_congr (row_at (Syn.shift M) (Syn.shift k) (Syn.shift o) (var 0)).eqSymm
    (.eqRefl _) (digit_bound _ _ _ _ hM)

theorem low_raw_bound (M k o : PTm n) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] lt (lowRaw M k o) (rawBound (M*M) (totientT (M*M))) :=
  packed_lt row (M*M) (args M k o) (succ (totientT (M*M))) (bounded M k o hM)

theorem low_raw_digit (M k o r : PTm n) (hM : Γ ⊢[PRAAx] le two M) (hr : Γ ⊢[PRAAx] lt r (M*M)) :
    Γ ⊢[PRAAx] rawDigit (lowRaw M k o) (totientT (M*M)) r ≐ lowDigit M k o r :=
  (packed_digit row (M*M) (args M k o) (succ (totientT (M*M))) r (bounded M k o hM) hr).eqTrans
    (row_at M k o r)

private theorem support_scan (M k o : PTm n) (hM : Γ ⊢[PRAAx] le two M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) :
    let Q := M*M
    Γ ⊢[PRAAx] formula (.all Q (supportSyntax (lowRaw M k o) Q (totientT Q))) := by
  simp only [formula,supportSyntax]
  ipra_enter [hr] with [hM,hk,ho] using [subst_count,subst_ap2,PTm.subst_mul,PTm.subst_succ,
    PTm.subst_zero,subst_lowRaw,subst_totientT]
  have read := low_raw_digit (Syn.shift M) (Syn.shift k) (Syn.shift o) (var 0) hM hr
  exact (congrMonus (.eqRefl one) (Common.congrEqb read (.eqRefl zero))).eqTrans
    (support_at _ _ _ _ hM hk ho hr)

private theorem product_scan (M k o : PTm n) (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    let Q := M*M
    Γ ⊢[PRAAx] formula (.all Q (.all (Syn.shift Q) (productSyntax (lowRaw M k o) Q (totientT Q)))) := by
  simp only [formula,productSyntax]
  ipra_enter [hr, hs] with [hM,h4,hk,ho,h] using
    [subst_count,subst_ap2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_lowRaw,subst_totientT,
      subst_squarePrincipal,dvd]
  let N := Syn.shift (Syn.shift M)
  let e := Syn.shift (Syn.shift k)
  let a := Syn.shift (Syn.shift o)
  let r : PTm (n+2) := var 1
  let s : PTm (n+2) := var 0
  let Q := N*N
  let H := totientT Q
  have hM' := le_of_lt hM
  have hp := Common.pos_of_one_le (Common.one_le_mul N N hM' hM')
  have prod := product_at N e a r s hM h4 hk ho h hr hs
  have rr := low_raw_digit N e a r hM hr
  have rs := low_raw_digit N e a s hM hs
  have rt := low_raw_digit N e a (rem (r*s) Q) hM (div_mod_at (x := r*s) hp).andE₂
  exact rt.eqTrans (prod.eqTrans (digitMul_congr H rr.eqSymm rs.eqSymm))

/-- The constructed word passes the existing exact generated table
recognizer at the fixed level (M^2). -/
theorem validity (M k o : PTm n) (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    Γ ⊢[PRAAx] formula (validitySyntax (lowRaw M k o) (M*M) (totientT (M*M))) := by
  let P := pw M k
  let Q := M*M
  let H := totientT Q
  let u := rem (unitIndex P o) Q
  have hM' := le_of_lt hM
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM' hM')
  have id : Γ ⊢[PRAAx] formula (identitySyntax (lowRaw M k o) Q H) :=
    (low_raw_digit M k o (rem one Q) hM (div_mod_at (x := one) hQ).andE₂).eqTrans
      (identity_at M k o hM' h4 hk ho h)
  have neg := negative_witness M k o hM h4 hk ho h
  have read := low_raw_digit M k o u hM neg.andE₁
  have witness : Γ ⊢[PRAAx] lt one (rawDigit (lowRaw M k o) H u) := lt_congr (.eqRefl _) read.eqSymm neg.andE₂
  refine .andI id (.andI (support_scan M k o hM hk ho) (.andI (product_scan M k o hM h4 hk ho h) (.exI u ?_)))
  simpa only [nonprincipalSyntax,formula,BFm.lt,BFm.le,Fm.subst_and,subst_lt,Fm.subst_eq,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_rawDigit,Syn.subst_inst_shift,Syn.subst_var,
    Syn.inst_zero,lt,le] using Prf.andI neg.andE₁ witness

/-- The ordinal of the exact descended character in the fixed-level list. -/
def lowOrdinal (M k o : PTm n) : PTm n := indexOfRaw (M*M) (lowRaw M k o)

ipra_subst lowOrdinal [indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,subst_lowRaw,subst_ap2,PTm.subst_mul]

theorem ordinal_lookup (M k o : PTm n) (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    let Q := M*M
    let j := lowOrdinal M k o
    Γ ⊢[PRAAx] lt j (count Q) ⋏ (rawAt Q j ≐ lowRaw M k o) :=
  indexOfRaw_lookup (M*M) (lowRaw M k o) (low_raw_bound M k o hM)
    (.iffMpr (retention_reflects _ _) (validity M k o hM h4 hk ho h))

theorem ordinal_digit (M k o r : PTm n) (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) (hr : Γ ⊢[PRAAx] lt r (M*M)) :
    Γ ⊢[PRAAx] digit (M*M) (lowOrdinal M k o) r ≐ lowDigit M k o r := by
  let Q := M*M
  let L := totientT Q
  let R := lowRaw M k o
  let j := lowOrdinal M k o
  have e : Γ ⊢[PRAAx] digit Q j r ≐ rawDigit R L r := by
    unfold digit
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [(ordinal_lookup M k o hM h4 hk ho h).andE₂, .eqRefl _, .eqRefl _] using [subst_rawDigit]
  exact e.eqTrans (low_raw_digit M k o r hM hr)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealDescendedPacket
