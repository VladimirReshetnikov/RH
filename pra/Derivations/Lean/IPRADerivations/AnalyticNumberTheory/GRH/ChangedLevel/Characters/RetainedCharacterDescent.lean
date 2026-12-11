import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterDescendedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedPrimitivePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawExtensionality

/-! The descended retained packet lifts to the original packet. Thus a
selected primitive packet is nontrivial on every proper reduction kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDescent

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ChangedLevelExponentPacket (changedRaw changedIndex liftRaw_bounded)
open ChangedLevelExponentPacketBounds (changedDigits_bounded)
open ChangedLevelExponentPacketValidity (changedRaw_digit_unit changedRaw_digit_nonunit source_support_at subst_changedRaw)
open ChangedLevelUnitProducts (unit_project)
open GeneratedExponentTables (block count rawAt subst_count subst_rawAt rawAt_bound indexOfRaw indexOfRaw_rawAt)
open RawCharacterVerifier (nonzeroT)
open RawExponentTableProgram (rawDigit totientT subst_rawDigit subst_totientT)
open RetainedCharacterDescendedDigits (lowerExponent lower_digit_unit lower_exponent_recovers)
open RetainedCharacterDescendedPacket (lowerRaw lowerOrdinal subst_lowerRaw lower_raw_digit lower_ordinal_lookup)
open RetainedCharacterRawExtensionality (raw_ext)
open RetainedCharacterReductionKernel (kernelTrivial)
open RetainedCharacterUnitExponent (digit exponent unit_digit)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces selected_primitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_lowerOrdinal {k : ℕ} (σ : Fin n → PTm k) (Q o m : PTm n) :
    Syn.subst σ (lowerOrdinal Q o m) =
      lowerOrdinal (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ m) := by
  simp only [lowerOrdinal, indexOfRaw, rank, subst_ap2, subst_lowerRaw]

private theorem raw_digit_congr {A B : PTm n} (h r : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] rawDigit A h r ≐ rawDigit B h r := by
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [e, .eqRefl h, .eqRefl r] using [subst_rawDigit]

private theorem raw_nonunit (Q o r : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count Q)) (hr : Γ ⊢[PRAAx] lt r Q)
    (hu : Γ ⊢[PRAAx] neg (gcd r Q ≐ one)) :
    Γ ⊢[PRAAx] rawDigit (rawAt Q o) (totientT Q) r ≐ zero := by
  let t := rawDigit (rawAt Q o) (totientT Q) r
  have hb := (source_support_at Q o r ho hr).eqTrans (eqb_of_ne hu)
  refine .orE (eq_or_ne t zero) Prf.hyp0 ?_
  ipra_branch hn with [hb]
  have oneBit : neg (t ≐ zero) :: Γ ⊢[PRAAx] nonzeroT t ≐ one :=
    (congrMonus (.eqRefl one) (eqb_of_ne hn)).eqTrans (monus_zero _)
  exact .botE _ (succ_ne_zero (a := zero) (oneBit.eqSymm.eqTrans hb))

private theorem lift_back_unit (Q o m r : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) (hr : Γ ⊢[PRAAx] lt r Q)
    (hu : Γ ⊢[PRAAx] gcd r Q ≐ one) :
    Γ ⊢[PRAAx] rawDigit (changedRaw m Q (lowerOrdinal Q o m)) (totientT Q) r ≐
      rawDigit (rawAt Q o) (totientT Q) r := by
  let j := lowerOrdinal Q o m
  let h := totientT m
  let H := totientT Q
  let v := quo H h
  let a := rem r m
  have ha := rem_lt' hm r
  have lower := lower_ordinal_lookup hQ hm hmQ ho ht
  have read := (raw_digit_congr h a lower.andE₂).eqTrans
    ((lower_raw_digit hQ hm hmQ ho ht a ha).eqTrans (lower_digit_unit Q o m a (unit_project hm hmQ hu)))
  have remove := (congrMonus read (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
  have scaled := (congrMul remove (.eqRefl v)).eqTrans
    ((mul_comm _ v).eqTrans (lower_exponent_recovers Q o m r hQ hm hmQ ho ht hu))
  have org : Γ ⊢[PRAAx] digit Q o r ≐ rawDigit (rawAt Q o) H r := by
    change Γ ⊢[PRAAx] rawDigit (rawAt Q o) H (rem r Q) ≐ _
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (rawAt Q o), .eqRefl H, rem_small hQ hr] using [subst_rawDigit]
  have top : Γ ⊢[PRAAx] rawDigit (changedRaw m Q j) H r ≐ _ :=
    changedRaw_digit_unit hm hQ hmQ lower.andE₁ r hr (eqb_of_eq hu)
  exact top.eqTrans ((congrSucc scaled).eqTrans ((unit_digit Q o r hQ ho hu).eqSymm.eqTrans org))

private theorem lift_back_at (Q o m r : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] rawDigit (changedRaw m Q (lowerOrdinal Q o m)) (totientT Q) r ≐
      rawDigit (rawAt Q o) (totientT Q) r := by
  refine .orE (eq_or_ne (gcd r Q) one) ?_ ?_
  · ipra_branch hu with [hQ, hm, hmQ, ho, ht, hr]
    exact lift_back_unit Q o m r hQ hm hmQ ho ht hr hu
  · ipra_branch hu with [hQ, hm, hmQ, ho, ht, hr]
    have lower := lower_ordinal_lookup hQ hm hmQ ho ht
    exact (changedRaw_digit_nonunit hm hQ hmQ lower.andE₁ r hr (eqb_of_ne hu)).eqTrans
      (raw_nonunit Q o r ho hr hu).eqSymm

/-- If all unit-kernel exponents are zero, the computed lower ordinal
really induces the original retained ordinal. -/
theorem lower_induces (Q o m : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) :
    Γ ⊢[PRAAx] induces m (lowerOrdinal Q o m) Q o := by
  let j := lowerOrdinal Q o m
  let A := changedRaw m Q j
  let B := rawAt Q o
  have lower := lower_ordinal_lookup hQ hm hmQ ho ht
  have bound : Γ ⊢[PRAAx] lt A (RawExponentTableProgram.rawBound Q (totientT Q)) :=
    liftRaw_bounded _ m Q (changedDigits_bounded m Q j hm hQ hmQ lower.andE₁)
  have same : Γ ⊢[PRAAx] A ≐ B := by
    refine raw_ext Q A B bound (rawAt_bound Q o ho) ?_
    ipra_enter_only [hr] with [hQ, hm, hmQ, ho, ht] using
      [subst_count, RetainedCharacterReductionKernel.subst_kernelTrivial, rem, subst_ap2]
    let sh (t : PTm n) := Syn.shift t
    simpa only [A, B, j, Syn.shift, sh, subst_changedRaw, subst_rawAt, subst_lowerOrdinal, subst_count] using
      lift_back_at (sh Q) (sh o) (sh m) (var 0) hQ hm hmQ ho ht hr
  have indices : Γ ⊢[PRAAx] changedIndex m Q j ≐ indexOfRaw Q B := by
    change Γ ⊢[PRAAx] indexOfRaw Q A ≐ indexOfRaw Q B
    ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2) with [.eqRefl Q, same] using [indexOfRaw, rank, subst_ap2]
  exact .andI (Common.one_le_of_pos hm) (.andI hmQ (.andI lower.andE₁
    (indices.eqTrans (indexOfRaw_rawAt Q o ho))))

/-- An actual retained primitive packet has a nontrivial unit character
on every proper divisor kernel. -/
theorem selected_kernel_nontrivial (Q target m : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt target (count Q))
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmq : Γ ⊢[PRAAx] dvd m (conductor Q target)) (hproper : Γ ⊢[PRAAx] lt m (conductor Q target)) :
    Γ ⊢[PRAAx] neg (kernelTrivial (conductor Q target) (primitiveOrdinal Q target) m) := by
  ipra_enter [ht] with [hQ, ho, hm, hmq, hproper]
  let q := conductor Q target
  let o := primitiveOrdinal Q target
  have pick := selected_induces Q target hQ ho
  have lower := lower_induces q o m (Common.pos_of_one_le pick.andE₁) hm hmq pick.andE₂.andE₂.andE₁ ht
  have bound := selected_primitive m (lowerOrdinal q o m) Q target hQ ho lower
  exact lt_irrefl q _ (lt_of_le_of_lt bound hproper)

#print axioms lower_induces
#print axioms selected_kernel_nontrivial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDescent
