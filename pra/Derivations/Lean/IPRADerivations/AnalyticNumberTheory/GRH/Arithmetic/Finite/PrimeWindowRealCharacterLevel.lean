import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealDescendedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawExtensionality

/-! The fixed-level ordinal induces the literal original generated character. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterLevel

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelExponentPacket (changedIndex liftDigit)
open ChangedLevelExponentPacketValidity (changedIndex_digit changedIndex_live scaleDigit sourceDigit_read subst_changedRaw)
open ChangedLevelUnitProducts (unit_project)
open GeneratedExponentTables (block count indexOfRaw indexOfRaw_rawAt rawAt rawAt_bound subst_count subst_rawAt)
open GeneratedRealCharacterDigits (squarePrincipal subst_squarePrincipal)
open GeneratedRealCharacterTable (digit digit_zero_of_nonunit subst_digit)
open PrimeWindowPeriodicCharacter (periodic_digit quotient_divides)
open PrimeWindowRealDescendedPacket (lowOrdinal subst_lowOrdinal ordinal_digit ordinal_lookup)
open PrimeWindowRealDescendedProduct (lowDigit uplift_at)
open RawExponentTableProgram (totientT subst_totientT subst_rawDigit)
open RetainedCharacterRawExtensionality (raw_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

private theorem subst_changedIndex {j : ℕ} (σ : Fin n → PTm j) (q Q o : PTm n) :
    Syn.subst σ (changedIndex q Q o) =
      changedIndex (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ o) := by
  simp only [changedIndex,indexOfRaw,rank,subst_ap2,subst_changedRaw]

private theorem induced_digit (M k o r : PTm n) (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) (hr : Γ ⊢[PRAAx] lt r (pw M k)) :
    let P := pw M k
    let Q := M*M
    let j := lowOrdinal M k o
    Γ ⊢[PRAAx] digit P o r ≐ digit P (changedIndex Q P j) r := by
  let P := pw M k
  let Q := M*M
  let j := lowOrdinal M k o
  let l := changedIndex Q P j
  let C := sndT (entry (block Q) j)
  let s := rem r Q
  let v := quo (totientT P) (totientT Q)
  have hM' := le_of_lt hM
  have hP := Common.pos_of_one_le (pw_one_le hM' k)
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM' hM')
  have hdiv := quotient_divides M k hM' hk
  have live := (ordinal_lookup M k o hM h4 hk ho h).andE₁
  have tgt := (changedIndex_live hQ hP hdiv live).andE₁
  have read : Γ ⊢[PRAAx] digit P l r ≐ liftDigit C Q P r :=
    (sourceDigit_read P l r tgt hr).eqSymm.eqTrans (changedIndex_digit hQ hP hdiv live r hr)
  have rs : Γ ⊢[PRAAx] lt s Q := (div_mod_at (x := r) hQ).andE₂
  have e : Γ ⊢[PRAAx] digit P o r ≐ digit P o s := by
    have remR := (Division.div_mod_of_lt hP hr).andE₂
    have e : Γ ⊢[PRAAx] digit P o r ≐ digit P o (rem r P) := by
      ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl P,.eqRefl o,remR.eqSymm] using [subst_digit]
    exact e.eqTrans (periodic_digit M k o r hM' h4 hk ho h)
  have eqLow : Γ ⊢[PRAAx] entry C s ≐ lowDigit M k o s :=
    (sourceDigit_read Q j s live rs).eqTrans (ordinal_digit M k o s hM h4 hk ho h rs)
  refine .orE (eq_or_ne (gcd r P) one) ?_ ?_
  · let Δ := (gcd r P ≐ one)::Γ
    have hur : Δ ⊢[PRAAx] gcd r P ≐ one := Prf.hyp0
    have hus := unit_project hQ.wk hdiv.wk hur
    have up := uplift_at M k o s hM.wk hk.wk ho.wk h.wk rs.wk hus
    have rd : Δ ⊢[PRAAx] liftDigit C Q P r ≐ scaleDigit v (lowDigit M k o s) :=
      (congrMul (eqb_of_eq hur) (congrSucc (congrMul (congrMonus eqLow.wk (.eqRefl _)) (.eqRefl v)))).eqTrans (one_mul _)
    exact e.wk.eqTrans (up.eqTrans (rd.eqSymm.eqTrans read.wk.eqSymm))
  · let Δ := neg (gcd r P ≐ one)::Γ
    have hur : Δ ⊢[PRAAx] neg (gcd r P ≐ one) := Prf.hyp0
    have off := digit_zero_of_nonunit P o r ho.wk hr.wk hur
    have target : Δ ⊢[PRAAx] liftDigit C Q P r ≐ zero :=
      (congrMul (eqb_of_ne hur) (.eqRefl _)).eqTrans (zero_mul _)
    exact off.eqTrans (target.eqSymm.eqTrans read.wk.eqSymm)

/-- The computed low ordinal induces the exact original high ordinal,
as certified by the literal retained digit tables. -/
theorem induced_ordinal (M k o : PTm n) (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M)
    (hk : Γ ⊢[PRAAx] le two k) (ho : Γ ⊢[PRAAx] lt o (count (pw M k)))
    (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    Γ ⊢[PRAAx] changedIndex (M*M) (pw M k) (lowOrdinal M k o) ≐ o := by
  let P := pw M k
  let Q := M*M
  let j := lowOrdinal M k o
  let l := changedIndex Q P j
  have hM' := le_of_lt hM
  have hP := Common.pos_of_one_le (pw_one_le hM' k)
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM' hM')
  have hdiv := quotient_divides M k hM' hk
  have live := (ordinal_lookup M k o hM h4 hk ho h).andE₁
  have tgt := (changedIndex_live hQ hP hdiv live).andE₁
  have eq := raw_ext P (rawAt P l) (rawAt P o) (rawAt_bound P l tgt) (rawAt_bound P o ho) (by
    ipra_enter [hr] with [hM,h4,hk,ho,h] using
      [P,Q,j,l,subst_rawAt,subst_totientT,subst_count,subst_digit,subst_changedIndex,subst_lowOrdinal,
        subst_squarePrincipal,subst_ap2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,dvd]
    exact (induced_digit (Syn.shift M) (Syn.shift k) (Syn.shift o) (var 0) hM h4 hk ho h hr).eqSymm)
  have ranks : Γ ⊢[PRAAx] indexOfRaw P (rawAt P l) ≐ indexOfRaw P (rawAt P o) := by
    ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2) with [.eqRefl P, eq] using [indexOfRaw,rank,subst_ap2]
  exact (indexOfRaw_rawAt P l tgt).eqSymm.eqTrans (ranks.eqTrans (indexOfRaw_rawAt P o ho))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterLevel
