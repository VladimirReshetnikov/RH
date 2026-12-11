import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedPrimitivePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawExtensionality

/-! Standard interpretation of the native retained conductor and ordinal.
The packet equality used here is literal equality of its bounded raw
exponent vector, recovered from the uniqueness of its character values. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimitivePacketReading

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_eq_single holds_le holds_lt eval_rem eval_shift)
open StandardGaussianFiniteFolds (eval_numeral)
open NonprincipalExponentCoefficient (TableMatches)
open GeneratedExponentTables (count block block_entry rawAt rawAt_bound indexOfRaw indexOfRaw_rawAt
  matches_congr exists_retained_matching read_rawAt_valid)
open RawExponentTableProgram (rawTable rawDigit totientT read_rawDigit read_totientT)
open RawCharacterVerifier (digits digits_le validityBit read_validityBit)
open RawCharacterCoverage (matches_iff_digit_value validityBit_iff_exists_matching)
open CharacterExponentValidity (digitValue_inj)
open RetainedCharacterRawExtensionality (raw_ext)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces conductor_le)
open ChangedLevelExponentPacket (changedIndex changedIndex_matches)
open DirichletCharacter

variable {n : ℕ}

/-- The literal packet at an ordinal, read as a specified ordinary
Dirichlet character. -/
def PacketMatches (q i : PTm n) (e : Fin n → ℕ)
    (χ : DirichletCharacter ℂ (termValue q e)) : Prop :=
  let p := entry (block q) i
  TableMatches (sndT p) q (fstT p) e χ

theorem packet_matches_iff (q i : PTm n) (e : Fin n → ℕ)
    (hi : termValue i e < termValue (count q) e) (χ : DirichletCharacter ℂ (termValue q e)) :
    PacketMatches q i e χ ↔
      TableMatches (rawTable (rawAt q i) q (totientT q)) q (totientT q) e χ := by
  let p := entry (block q) i
  have h := block_entry (Γ := [lt i (count q)]) q i Prf.hyp0
  have bound := (holds_lt i (count q) e).2 hi
  have hC := eval_eq_single e bound ((congrSnd h).eqTrans (snd_pair _ _))
  have hh := eval_eq_single e bound ((congrFst h).eqTrans (fst_pair _ _))
  exact ⟨matches_congr _ _ _ _ _ e χ hC.symm hh.symm, matches_congr _ _ _ _ _ e χ hC hh⟩

private theorem matching_exists (q i : PTm n) (e : Fin n → ℕ) [NeZero (termValue q e)]
    (hi : termValue i e < termValue (count q) e) :
    ∃ χ : DirichletCharacter ℂ (termValue q e), χ ≠ 1 ∧ PacketMatches q i e χ := by
  have hq := NeZero.pos (termValue q e)
  have hh : 0 < termValue (totientT q) e := by
    rw [read_totientT _ _ hq]
    exact Nat.totient_pos.2 hq
  have valid := read_rawAt_valid q i e hq hi
  obtain ⟨χ, nonprincipal, matchCode⟩ := (validityBit_iff_exists_matching _ _ _ e hh).1
    ((read_validityBit _ _ _ _ hq hh).2 valid)
  exact ⟨χ, nonprincipal, (packet_matches_iff q i e hi χ).2 matchCode⟩

private theorem match_unique (q i : PTm n) (e : Fin n → ℕ) [NeZero (termValue q e)]
    (hi : termValue i e < termValue (count q) e) {χ ψ : DirichletCharacter ℂ (termValue q e)}
    (hχ : PacketMatches q i e χ) (hψ : PacketMatches q i e ψ) : χ = ψ := by
  have χdigits := (matches_iff_digit_value _ _ _ e χ).1 ((packet_matches_iff q i e hi χ).1 hχ)
  have ψdigits := (matches_iff_digit_value _ _ _ e ψ).1 ((packet_matches_iff q i e hi ψ).1 hψ)
  ext x
  let y : ZMod (termValue q e) := x
  change χ y = ψ y
  rw [← y.natCast_zmod_val]
  exact (χdigits _ y.val_lt).trans (ψdigits _ y.val_lt).symm

private def digitAgreement (q a b : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift q) ⟶
    (rawDigit (Syn.shift a) (totientT (Syn.shift q)) (var 0) ≐
      rawDigit (Syn.shift b) (totientT (Syn.shift q)) (var 0)))

/-- A positive-modulus character has only one matching retained ordinal. -/
theorem matching_ordinal_unique (q a b : PTm n) (e : Fin n → ℕ) [NeZero (termValue q e)]
    (ha : termValue a e < termValue (count q) e) (hb : termValue b e < termValue (count q) e)
    (χ : DirichletCharacter ℂ (termValue q e))
    (hA : PacketMatches q a e χ) (hB : PacketMatches q b e χ) : termValue a e = termValue b e := by
  let A := rawAt q a
  let B := rawAt q b
  let h := totientT q
  let agrees := digitAgreement q A B
  have heA := (matches_iff_digit_value A q h e χ).1 ((packet_matches_iff q a e ha χ).1 hA)
  have heB := (matches_iff_digit_value B q h e χ).1 ((packet_matches_iff q b e hb χ).1 hB)
  have hq := NeZero.pos (termValue q e)
  have htot : 0 < termValue h e := by
    rw [read_totientT _ _ hq]
    exact Nat.totient_pos.2 hq
  have eqDigits : naturalTerms.Holds agrees e := by
    change ∀ x, naturalTerms.Holds (lt (var 0) (Syn.shift q)) (Fin.cases x e) →
      termValue (rawDigit (Syn.shift A) (totientT (Syn.shift q)) (var 0)) (Fin.cases x e) =
        termValue (rawDigit (Syn.shift B) (totientT (Syn.shift q)) (var 0)) (Fin.cases x e)
    intro x hx
    have ht := (holds_lt _ _ _).1 hx
    change x < termValue (Syn.shift q) (Fin.cases x e) at ht
    rw [eval_shift] at ht
    have hshift : termValue (totientT (Syn.shift q)) (Fin.cases x e) = termValue h e := by
      rw [show totientT (Syn.shift q) = Syn.shift h from
        (RawExponentTableProgram.subst_totientT (fun j => var j.succ) q).symm, eval_shift]
    rw [read_rawDigit, read_rawDigit, hshift, eval_shift, eval_shift]
    exact digitValue_inj htot (digits_le _ _ _) (digits_le _ _ _) ((heA x ht).symm.trans (heB x ht))
  let Γ := [agrees, lt b (count q), lt a (count q)]
  have eqRaw : Γ ⊢[PRAAx] A ≐ B :=
    raw_ext q A B (rawAt_bound q a Prf.hyp2) (rawAt_bound q b Prf.hyp1) Prf.hyp0
  have eqIndex : Γ ⊢[PRAAx] indexOfRaw q A ≐ indexOfRaw q B := by
    ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2) with [.eqRefl q, eqRaw]
      using [indexOfRaw, LeanProofs.IPRA.Foundations.FilteredEnumeration.rank, subst_ap2]
  have proof : Γ ⊢[PRAAx] a ≐ b :=
    (indexOfRaw_rawAt q a Prf.hyp2).eqSymm.eqTrans (eqIndex.eqTrans (indexOfRaw_rawAt q b Prf.hyp1))
  exact naturalTerms_sound proof e (by simp [Γ, eqDigits, (holds_lt _ _ _).2 ha, (holds_lt _ _ _).2 hb])

private theorem inducing_from_factorization (q Q target : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] [NeZero (termValue Q e)]
    (ht : termValue target e < termValue (count Q) e)
    (χ : DirichletCharacter ℂ (termValue Q e)) (hχ : χ ≠ 1)
    (hm : PacketMatches Q target e χ) (factors : χ.FactorsThrough (termValue q e)) :
    ∃ i : ℕ, naturalTerms.Holds (induces q (num i) Q target) e := by
  obtain ⟨hd, ψ, hLift⟩ := factors
  have hψ : ψ ≠ 1 := by
    intro h
    apply hχ
    rw [hLift, h, DirichletCharacter.changeLevel_one]
  obtain ⟨i, hi, hSource⟩ := exists_retained_matching q e ψ hψ
  have hi' : termValue (num i : PTm n) e < termValue (count q) e := by simpa only [eval_numeral] using hi
  have hPacket := (packet_matches_iff q (num i) e hi' ψ).2 hSource
  obtain ⟨ho, hm'⟩ := changedIndex_matches q Q (num i) e hd hi' ψ hψ hPacket
  have hm'' : PacketMatches Q (changedIndex q Q (num i)) e χ := hLift.symm ▸ hm'
  have eq := matching_ordinal_unique Q _ target e ho ht χ hm'' hm
  refine ⟨i, (holds_lt _ _ _).2 (NeZero.pos _), ?_, (holds_lt _ _ _).2 hi', eq⟩
  change termValue (rem Q q) e = 0
  rw [eval_rem _ _ _ (NeZero.pos _)]
  exact Nat.mod_eq_zero_of_dvd hd

private theorem induced_reading (q i Q target : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue Q e)] (ht : termValue target e < termValue (count Q) e)
    (χ : DirichletCharacter ℂ (termValue Q e)) (hm : PacketMatches Q target e χ)
    (h : naturalTerms.Holds (induces q i Q target) e) :
    ∃ (hd : termValue q e ∣ termValue Q e) (ψ : DirichletCharacter ℂ (termValue q e)),
      PacketMatches q i e ψ ∧ changeLevel hd ψ = χ := by
  rcases h with ⟨hp, hdiv, hi, eq⟩
  have hq := (holds_lt _ _ _).1 hp
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  change termValue (rem Q q) e = 0 at hdiv
  rw [eval_rem _ _ _ hq] at hdiv
  have hd := Nat.dvd_of_mod_eq_zero hdiv
  have hi' := (holds_lt _ _ _).1 hi
  obtain ⟨ψ, hψ, hp⟩ := matching_exists q i e hi'
  obtain ⟨ho, hLift⟩ := changedIndex_matches q Q i e hd hi' ψ hψ hp
  let χ' := changeLevel hd ψ
  have hLift' := (packet_matches_iff Q (changedIndex q Q i) e ho χ').1 hLift
  have sameRaw := GeneratedExponentTables.read_index_congr Q target (changedIndex q Q i) e eq.symm
  have sameTable :
      termValue (rawTable (rawAt Q target) Q (totientT Q)) e =
        termValue (rawTable (rawAt Q (changedIndex q Q i)) Q (totientT Q)) e :=
    eval_eq_single (A := rawAt Q target ≐ rawAt Q (changedIndex q Q i)) e sameRaw (by
      ipra_congr (rawTable (var 0) (var 1) (var 2) : PTm 3)
        with [Prf.hyp0, .eqRefl Q, .eqRefl (totientT Q)])
  have hm' := (packet_matches_iff Q target e ht χ').2
    (matches_congr _ _ _ _ _ e χ' sameTable rfl hLift')
  exact ⟨hd, ψ, hp, match_unique Q target e ht hm' hm⟩

theorem selected_induces_holds (Q target : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue Q e)] (ht : termValue target e < termValue (count Q) e) :
    naturalTerms.Holds (induces (conductor Q target) (primitiveOrdinal Q target) Q target) e := by
  let pos := le one Q
  let live := lt target (count Q)
  have hpos : naturalTerms.Holds pos e := by
    apply (holds_le _ _ _).2
    change 1 ≤ termValue Q e
    exact Nat.succ_le_of_lt (NeZero.pos _)
  have hlive := (holds_lt _ _ _).2 ht
  exact naturalTerms_sound
    (selected_induces (Γ := [live, pos]) Q target (Common.pos_of_one_le Prf.hyp1) Prf.hyp0) e
    (by simp [hpos, live, hlive])

/-- The computed modulus is the conventional character conductor. Its
selected packet denotes a primitive character whose change of level
is exactly the original character. -/
theorem selected_primitive_reading (Q target : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue Q e)] (ht : termValue target e < termValue (count Q) e)
    (χ : DirichletCharacter ℂ (termValue Q e)) (hχ : χ ≠ 1) (hm : PacketMatches Q target e χ) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    termValue q e = χ.conductor ∧
      ∃ (hd : termValue q e ∣ termValue Q e) (ψ : DirichletCharacter ℂ (termValue q e)),
        PacketMatches q o e ψ ∧ ψ.IsPrimitive ∧ changeLevel hd ψ = χ := by
  intro q o
  let pos := le one Q
  have hpos : naturalTerms.Holds pos e := by
    apply (holds_le _ _ _).2
    change 1 ≤ termValue Q e
    exact Nat.succ_le_of_lt (NeZero.pos _)
  have selected := selected_induces_holds Q target e ht
  obtain ⟨hd, ψ, hPacket, hLift⟩ := induced_reading q o Q target e ht χ hm selected
  have hcond : χ.conductor = ψ.conductor := by
    rw [← hLift, DirichletCharacter.conductor_changeLevel]
  have hqPos := Nat.pos_of_ne_zero (fun hzero => NeZero.ne (termValue Q e) (Nat.eq_zero_of_zero_dvd (hzero ▸ hd)))
  have down := Nat.le_of_dvd hqPos ψ.conductor_dvd_level
  let c : PTm n := num χ.conductor
  have hc : termValue c e = χ.conductor := eval_numeral _ _
  letI : NeZero (termValue c e) := ⟨fun h => χ.conductor_ne_zero (hc.symm.trans h)⟩
  have factors : χ.FactorsThrough (termValue c e) := hc.symm ▸ χ.factorsThrough_conductor
  obtain ⟨i, hInduces⟩ := inducing_from_factorization c Q target e ht χ hχ hm factors
  have up := naturalTerms_sound
    (conductor_le (Γ := [induces c (num i) Q target, pos]) c (num i) Q target
      (Common.pos_of_one_le Prf.hyp1) Prf.hyp0)
    e (by simp [hpos, hInduces])
  have condEq := Nat.le_antisymm (((holds_le _ _ _).1 up).trans_eq hc) (hcond.le.trans down)
  have primitive : ψ.IsPrimitive := (isPrimitive_def _).2 (hcond.symm.trans condEq.symm)
  exact ⟨condEq, hd, ψ, hPacket, primitive, hLift⟩

private theorem primitive_source_eq {M N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hM : M = χ.conductor) (hd : M ∣ N)
    (ψ : DirichletCharacter ℂ M) (hLift : changeLevel hd ψ = χ) :
    ψ = hM.symm ▸ χ.primitiveCharacter := by
  subst M
  exact changeLevel_injective hd (hLift.trans χ.changeLevel_primitiveCharacter.symm)

/-- At the computed conductor the actual packet matches Mathlib's
conventional primitive inducing character. -/
theorem selected_matches_primitiveCharacter (Q target : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue Q e)] (ht : termValue target e < termValue (count Q) e)
    (χ : DirichletCharacter ℂ (termValue Q e)) (hχ : χ ≠ 1) (hm : PacketMatches Q target e χ) :
    ∃ hq : termValue (conductor Q target) e = χ.conductor,
      PacketMatches (conductor Q target) (primitiveOrdinal Q target) e (hq.symm ▸ χ.primitiveCharacter) := by
  obtain ⟨hq, hd, ψ, hPacket, _, hLift⟩ := selected_primitive_reading Q target e ht χ hχ hm
  exact ⟨hq, primitive_source_eq χ hq hd ψ hLift ▸ hPacket⟩

#print axioms selected_primitive_reading
#print axioms selected_matches_primitiveCharacter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimitivePacketReading
