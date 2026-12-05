import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendrePacket
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterAugmentedTable

/-! Compute the retained level-qd packet for the actual Legendre twist
of an augmented level-q character. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistOrdinal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterExponentValidity (digitMul digitValue digitValue_mul digitValue_zero digitValue_one)
open ChangedLevelExponentPacket (liftRaw liftRaw_matches changeLevel_nat_unit)
open DirichletCharacter
open GeneratedExponentTables (block block_entry count indexOfRaw matches_congr rawAt read_indexOfRaw_lookup
  read_retention)
open NonprincipalExponentCoefficient (TableMatches)
open PrimeRemainderLegendrePacket (legendreRaw)
open RawCharacterCoverage (matches_iff_digit_value validityBit_iff_exists_matching)
open RawCharacterVerifier (digitMulT digits nonzeroT read_validityBit validityBit)
open RawExponentTableProgram (rawBound rawDigit rawTable totientT read_totientT read_rawDigit)
open RetainedCharacterAugmentedTable (augmentedRaw augmented_retained augmented_principal)
open RetainedCharacterPrincipalCode (principalRaw principal_digit)
open RetainedCharacterRawProduct (rawProduct raw_product_bound raw_product_digit)
open StandardArithmetic (eval_add eval_eq_single eval_monus eval_mul eval_rem eval_succ holds_le holds_lt)
open StandardEuclideanReading (eval_eqb eval_gcd)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twistRaw (q d a : PTm n) : PTm n :=
  let Q := q*d
  rawProduct Q (liftRaw (rawTable a q (totientT q)) q Q)
    (liftRaw (rawTable (legendreRaw d) d (totientT d)) d Q)

def twistIndex (q d i : PTm n) : PTm n :=
  indexOfRaw (q*d) (twistRaw q d (augmentedRaw q i))

ipra_subst twistRaw [RetainedCharacterRawProduct.subst_rawProduct,ChangedLevelExponentPacket.subst_liftRaw,
  RawExponentTableProgram.subst_rawTable,RawExponentTableProgram.subst_totientT,
  PrimeRemainderLegendrePacket.subst_legendreRaw]
ipra_subst twistIndex [GeneratedExponentTables.indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,
  RetainedCharacterAugmentedTable.subst_augmentedRaw]

private def ordinalBody : PTm 2 := twistIndex (fstT (var 1)) (sndT (var 1)) (var 0)

def table (q d : PTm n) : PTm n := sequence ordinalBody (succ (count q)) (pairT q d)

theorem table_length (q d : PTm n) :
    Γ ⊢[PRAAx] length (table q d) ≐ succ (count q) :=
  sequence_length _ _ _

theorem table_entry (q d i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (count q))) :
    Γ ⊢[PRAAx] entry (table q d) i ≐ twistIndex q d i := by
  refine (sequence_decode ordinalBody hi).eqTrans ?_
  simp only [ordinalBody,inst2,subst_twistIndex,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (twistIndex (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair q d,snd_pair q d,.eqRefl i] using [subst_twistIndex]

private theorem read_nonzero (a : PTm n) (e : Fin n → ℕ) :
    termValue (nonzeroT a) e = if termValue a e = 0 then 0 else 1 := by
  rw [nonzeroT,eval_monus,eval_eqb,show termValue (zero : PTm n) e = 0 from rfl,
    show termValue (one : PTm n) e = 1 from rfl]
  split <;> rfl

private theorem read_digit_product (h a b : PTm n) (e : Fin n → ℕ) (hh : 0 < termValue h e) :
    termValue (digitMulT h a b) e = digitMul (termValue h e) (termValue a e) (termValue b e) := by
  unfold digitMulT digitMul
  simp only [eval_mul,eval_add,eval_rem _ _ _ hh,eval_monus,read_nonzero]
  rw [show termValue (one : PTm n) e = 1 from rfl]
  by_cases ha : termValue a e = 0 <;> by_cases hb : termValue b e = 0 <;> simp [ha,hb]

private theorem product_matches (Q a b : PTm n) (e : Fin n → ℕ) [NeZero (termValue Q e)]
    (χ ψ : DirichletCharacter ℂ (termValue Q e))
    (ha : TableMatches (rawTable a Q (totientT Q)) Q (totientT Q) e χ)
    (hb : TableMatches (rawTable b Q (totientT Q)) Q (totientT Q) e ψ) :
    termValue (rawProduct Q a b) e < termValue (rawBound Q (totientT Q)) e ∧
      TableMatches (rawTable (rawProduct Q a b) Q (totientT Q)) Q (totientT Q) e (χ*ψ) := by
  let M := totientT Q
  have hQ := NeZero.pos (termValue Q e)
  have hM : 0 < termValue M e := (read_totientT Q e hQ).symm ▸ Nat.totient_pos.2 hQ
  let P := le one Q
  have hP : naturalTerms.Holds P e := (holds_le _ _ e).2 hQ
  have bound : [P] ⊢[PRAAx] lt (rawProduct Q a b) (rawBound Q M) :=
    raw_product_bound Q a b (Common.pos_of_one_le Prf.hyp0)
  refine ⟨(holds_lt _ _ e).1 (naturalTerms_sound bound e (by simp [hP])), ?_⟩
  apply (matches_iff_digit_value _ _ _ _ _).2
  intro j hj
  let I := lt (num j) Q
  have hI : naturalTerms.Holds I e := (holds_lt _ _ e).2 (by simpa only [eval_numeral] using hj)
  have law := naturalTerms_sound (Γ := [I,P])
    (raw_product_digit Q a b (num j) (Common.pos_of_one_le Prf.hyp1) Prf.hyp0)
    e (by simp [hP,hI])
  change termValue (rawDigit (rawProduct Q a b) M (num j)) e =
    termValue (digitMulT M (rawDigit a M (num j)) (rawDigit b M (num j))) e at law
  rw [read_digit_product _ _ _ e hM,read_rawDigit,read_rawDigit,read_rawDigit,eval_numeral] at law
  change digits (termValue (rawProduct Q a b) e) (termValue M e) j =
    digitMul (termValue M e) (digits (termValue a e) (termValue M e) j)
      (digits (termValue b e) (termValue M e) j) at law
  rw [MulChar.mul_apply,law,digitValue_mul hM]
  exact congrArg₂ _ ((matches_iff_digit_value _ _ _ _ _).1 ha j hj)
    ((matches_iff_digit_value _ _ _ _ _).1 hb j hj)

noncomputable def twistedCharacter {q d Q : ℕ} (hd : Nat.Prime d) (hqQ : q ∣ Q) (hdQ : d ∣ Q)
    (χ : DirichletCharacter ℂ q) : DirichletCharacter ℂ Q :=
  changeLevel hqQ χ * changeLevel hdQ (QuadraticCharacterReading.character d hd)

/-- The product is nonprincipal because one can test it on the unit
whose level-q coordinate is one and whose level-d coordinate is a
quadratic nonresidue. -/
theorem twisted_ne_principal {q d Q : ℕ} [NeZero q]
    (hQ : Q = q*d) (hd : Nat.Prime d) (hodd : d%2 = 1) (hc : Nat.Coprime q d)
    (hqQ : q ∣ Q) (hdQ : d ∣ Q) (χ : DirichletCharacter ℂ q) :
    twistedCharacter hd hqQ hdQ χ ≠ 1 := by
  subst Q
  letI : Fact (Nat.Prime d) := ⟨hd⟩
  letI : NeZero d := ⟨hd.ne_zero⟩
  have hodd' : ringChar (ZMod d) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' hodd'
  let i := Nat.chineseRemainder hc 1 (a : ZMod d).val
  let k : ℕ := i.val
  have hqCast : (k : ZMod q) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff k 1 q).2 i.property.1
  have hdCast : (k : ZMod d) = a :=
    ((ZMod.natCast_eq_natCast_iff k (a : ZMod d).val d).2 i.property.2).trans
      (ZMod.natCast_zmod_val (a : ZMod d))
  have uq : IsUnit (k : ZMod q) := hqCast ▸ isUnit_one
  have ud : IsUnit (k : ZMod d) := hdCast ▸ a.isUnit
  have uk : IsUnit (k : ZMod (q*d)) :=
    (ZMod.isUnit_iff_coprime k (q*d)).2 (Nat.Coprime.mul_right
      ((ZMod.isUnit_iff_coprime k q).1 uq) ((ZMod.isUnit_iff_coprime k d).1 ud))
  intro h
  have eval := congrArg (fun C : DirichletCharacter ℂ (q*d) => C (k : ℕ)) h
  rw [twistedCharacter,MulChar.mul_apply,MulChar.one_apply uk,changeLevel_nat_unit hqQ χ uk,
    changeLevel_nat_unit hdQ (QuadraticCharacterReading.character d hd) uk,ZMod.natCast_mod,
    ZMod.natCast_mod,hqCast,hdCast,map_one,_root_.one_mul] at eval
  change ((quadraticChar (ZMod d) (a : ZMod d) : ℤ) : ℂ) = 1 at eval
  rw [ha] at eval
  norm_num at eval

private theorem block_fields (Q i : PTm n) (e : Fin n → ℕ)
    (hi : termValue i e < termValue (count Q) e) :
    let p := entry (block Q) i
    termValue (fstT p) e = termValue (totientT Q) e ∧
      termValue (sndT p) e = termValue (rawTable (rawAt Q i) Q (totientT Q)) e := by
  intro p
  let I := lt i (count Q)
  have H : naturalTerms.Holds I e := (holds_lt _ _ e).2 hi
  have pr : [I] ⊢[PRAAx] fstT p ≐ totientT Q ⋏ sndT p ≐ rawTable (rawAt Q i) Q (totientT Q) :=
    let hp := block_entry Q i Prf.hyp0
    .andI ((congrFst hp).eqTrans (fst_pair _ _)) ((congrSnd hp).eqTrans (snd_pair _ _))
  exact naturalTerms_sound pr e (by simp [H])

private theorem rank_matches (Q A : PTm n) (e : Fin n → ℕ) [NeZero (termValue Q e)]
    (hb : termValue A e < termValue (rawBound Q (totientT Q)) e)
    (χ : DirichletCharacter ℂ (termValue Q e)) (hn : χ ≠ 1)
    (hm : TableMatches (rawTable A Q (totientT Q)) Q (totientT Q) e χ) :
    let i := indexOfRaw Q A
    let p := entry (block Q) i
    termValue i e < termValue (count Q) e ∧ TableMatches (sndT p) Q (fstT p) e χ := by
  intro i p
  have hQ := NeZero.pos (termValue Q e)
  have hM : 0 < termValue (totientT Q) e := by rw [read_totientT Q e hQ]; exact Nat.totient_pos.2 hQ
  have good : termValue (validityBit A Q (totientT Q)) e = 1 :=
    (validityBit_iff_exists_matching A Q (totientT Q) e hM).2 ⟨χ,hn,hm⟩
  have hk := (read_retention Q A e hQ).2 ((read_validityBit A Q (totientT Q) e hQ hM).1 good)
  obtain ⟨hi,hr⟩ := read_indexOfRaw_lookup Q A e hb hk
  obtain ⟨hp,hd⟩ := block_fields Q i e hi
  have row : TableMatches (rawTable (rawAt Q i) Q (totientT Q)) Q (totientT Q) e χ := by
    apply (matches_iff_digit_value _ _ _ _ _).2
    intro j hj
    rw [hr]
    exact (matches_iff_digit_value _ _ _ _ _).1 hm j hj
  exact ⟨hi,matches_congr _ _ _ _ Q e χ hd hp row⟩

/-- The computed ordinal is live and its actual generated packet
represents the product of the two changed-level characters. -/
theorem index_matches (q d i : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] [NeZero (termValue d e)] [NeZero (termValue (q*d) e)]
    (hd : Nat.Prime (termValue d e)) (hodd : termValue d e % 2 = 1)
    (hc : Nat.Coprime (termValue q e) (termValue d e))
    (χ : DirichletCharacter ℂ (termValue q e))
    (hm : TableMatches (rawTable (augmentedRaw q i) q (totientT q)) q (totientT q) e χ) :
    let Q := q*d
    let p := entry (block Q) (twistIndex q d i)
    let hqQ : termValue q e ∣ termValue Q e := by rw [eval_mul]; exact Nat.dvd_mul_right _ _
    let hdQ : termValue d e ∣ termValue Q e := by rw [eval_mul]; exact Nat.dvd_mul_left _ _
    termValue (twistIndex q d i) e < termValue (count Q) e ∧
      TableMatches (sndT p) Q (fstT p) e (twistedCharacter hd hqQ hdQ χ) := by
  intro Q p hqQ hdQ
  let A := rawTable (augmentedRaw q i) q (totientT q)
  let B := rawTable (legendreRaw d) d (totientT d)
  let ψ := QuadraticCharacterReading.character (termValue d e) hd
  have ha := (liftRaw_matches A q Q e hqQ χ hm).2
  have hb := (liftRaw_matches B d Q e hdQ ψ (PrimeRemainderLegendrePacket.raw_matches d e hd hodd)).2
  obtain ⟨bound,matchCode⟩ := product_matches Q (liftRaw A q Q) (liftRaw B d Q) e
    (changeLevel hqQ χ) (changeLevel hdQ ψ) ha hb
  exact rank_matches Q (twistRaw q d (augmentedRaw q i)) e bound (twistedCharacter hd hqQ hdQ χ)
    (twisted_ne_principal (eval_mul q d e) hd hodd hc hqQ hdQ χ) matchCode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistOrdinal
