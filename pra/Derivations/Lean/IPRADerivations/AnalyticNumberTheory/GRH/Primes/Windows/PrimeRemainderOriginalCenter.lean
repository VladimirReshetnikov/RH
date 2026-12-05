import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterRow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistOrdinal
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterLFunctionReading

/-! Supply the computed Legendre-twist ordinals to the original finite
center fold, including the untwisted principal slot. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open CenteredGeometricPrimeMoment (Data)
open CharacterExponentValidity (digitValue digitValue_zero digitValue_one)
open ComplexLogarithmRemainder (re)
open DirichletCharacter
open GaussianRationalL1 (rawDen rawGaussian)
open GeneratedExponentTables (block block_entry count rawAt matches_congr)
open NonprincipalExponentCoefficient (TableMatches)
open PrimeRemainderCenterObservation (center withChartCenter chart_center_rounding)
open PrimeRemainderTwistOrdinal (table table_entry twistedCharacter index_matches)
open Products (fact)
open RawCharacterCoverage (matches_iff_digit_value)
open RawCharacterLFunctionReading (live_packet_matches)
open RawCharacterVerifier (digits)
open RawExponentTableProgram (rawDigit rawTable totientT read_rawDigit)
open RetainedCharacterAugmentedTable (augmentedRaw augmented_retained augmented_principal)
open RetainedCharacterPrincipalCode (principalRaw principal_digit)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardArithmetic (eval_eq_single eval_mul eval_succ holds_le holds_lt)
open StandardEuclideanReading (eval_eqb eval_gcd)
open StandardGaussianFiniteFolds (eval_numeral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem principal_matches (q : PTm n) (e : Fin n → ℕ) [NeZero (termValue q e)] :
    TableMatches (rawTable (principalRaw q) q (totientT q)) q (totientT q) e (1 : DirichletCharacter ℂ (termValue q e)) := by
  let Q := termValue q e
  let H := totientT q
  have hQ := NeZero.pos Q
  apply (matches_iff_digit_value _ _ _ _ _).2
  intro j hj
  let I := lt (num j) q
  let P := le one q
  have hI : naturalTerms.Holds I e := (holds_lt _ _ e).2 (by simpa only [eval_numeral] using hj)
  have hP : naturalTerms.Holds P e := (holds_le _ _ e).2 hQ
  have hd := naturalTerms_sound (Γ := [I,P]) (principal_digit q (num j)
    (Common.pos_of_one_le Prf.hyp1) Prf.hyp0) e (by simp [hI,hP])
  change termValue (rawDigit (principalRaw q) H (num j)) e =
    termValue (eqb (gcd (num j) q) one) e at hd
  rw [read_rawDigit,eval_eqb,eval_gcd _ _ _ hQ,eval_numeral,
    show termValue (one : PTm n) e = 1 from rfl] at hd
  change digits (termValue (principalRaw q) e) (termValue H e) j = _ at hd
  rw [hd]
  by_cases hu : j.Coprime Q
  · rw [if_pos hu,digitValue_one,MulChar.one_apply ((ZMod.isUnit_iff_coprime j Q).2 hu)]
  · rw [if_neg hu,digitValue_zero,MulChar.map_nonunit _
      (fun h => hu ((ZMod.isUnit_iff_coprime j Q).1 h))]

/-- Every original augmented ordinal represents a source character.
Only the terminal ordinal represents the principal character. -/
theorem augmented_matches (q i : PTm n) (e : Fin n → ℕ) [NeZero (termValue q e)]
    (hi : termValue i e < termValue (succ (count q)) e) :
    ∃ χ : DirichletCharacter ℂ (termValue q e),
      (χ = 1 ↔ termValue i e = termValue (count q) e) ∧
      TableMatches (rawTable (augmentedRaw q i) q (totientT q)) q (totientT q) e χ := by
  let k := termValue (count q) e
  rw [eval_succ] at hi
  have cases : termValue i e < k ∨ termValue i e = k := _root_.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
  rcases cases with h | h
  · let I := lt i (count q)
    let p := entry (block q) i
    have sem : naturalTerms.Holds I e := (holds_lt _ _ e).2 h
    obtain ⟨_,χ,hn,hm⟩ := live_packet_matches q i e h
    have fields : [I] ⊢[PRAAx] sndT p ≐ rawTable (rawAt q i) q (totientT q) ⋏ fstT p ≐ totientT q :=
      let b := block_entry q i Prf.hyp0
      .andI ((congrSnd b).eqTrans (snd_pair _ _)) ((congrFst b).eqTrans (fst_pair _ _))
    obtain ⟨ha,hb⟩ := naturalTerms_sound fields e (by simp [sem])
    have hSource := matches_congr _ _ _ _ q e χ ha.symm hb.symm hm
    have raw := naturalTerms_sound (Γ := [I]) (augmented_retained q i Prf.hyp0) e (by simp [sem])
    refine ⟨χ,⟨fun H => (hn H).elim,fun H => ((Nat.ne_of_lt h) H).elim⟩,?_⟩
    apply (matches_iff_digit_value _ _ _ _ _).2
    intro j hj
    change termValue (augmentedRaw q i) e = termValue (rawAt q i) e at raw
    rw [raw]
    exact (matches_iff_digit_value _ _ _ _ _).1 hSource j hj
  · let I := i ≐ count q
    have sem : naturalTerms.Holds I e := h
    have raw := naturalTerms_sound (Γ := [I]) (augmented_principal q i Prf.hyp0) e (by simp [sem])
    refine ⟨1,⟨fun _ => h,fun _ => rfl⟩,?_⟩
    apply (matches_iff_digit_value _ _ _ _ _).2
    intro j hj
    change termValue (augmentedRaw q i) e = termValue (principalRaw q) e at raw
    rw [raw]
    exact (matches_iff_digit_value _ _ _ _ _).1 (principal_matches q e) j hj

/-- Every entry of the computed table is live at level qd and matches
the actual quadratic twist of its decoded augmented source. -/
theorem table_reads_twists (q d i : PTm n) (e : Fin n → ℕ) [NeZero (termValue q e)]
    (hd : Nat.Prime (termValue d e)) (hodd : termValue d e % 2 = 1)
    (hc : Nat.Coprime (termValue q e) (termValue d e))
    (hi : termValue i e < termValue (succ (count q)) e) :
    let Q := q*d
    let j := entry (table q d) i
    let p := entry (block Q) j
    let hqQ : termValue q e ∣ termValue Q e := by rw [eval_mul]; exact Nat.dvd_mul_right _ _
    let hdQ : termValue d e ∣ termValue Q e := by rw [eval_mul]; exact Nat.dvd_mul_left _ _
    termValue j e < termValue (count Q) e ∧
      ∃ χ : DirichletCharacter ℂ (termValue q e),
        (χ = 1 ↔ termValue i e = termValue (count q) e) ∧
        TableMatches (rawTable (augmentedRaw q i) q (totientT q)) q (totientT q) e χ ∧
        TableMatches (sndT p) Q (fstT p) e (twistedCharacter hd hqQ hdQ χ) := by
  intro Q j p hqQ hdQ
  letI : NeZero (termValue d e) := ⟨hd.ne_zero⟩
  letI : NeZero (termValue Q e) := ⟨by rw [eval_mul]; exact Nat.mul_ne_zero (NeZero.ne _) hd.ne_zero⟩
  obtain ⟨χ,hprincipal,hχ⟩ := augmented_matches q i e hi
  obtain ⟨hj,h⟩ := index_matches q d i e hd hodd hc χ hχ
  let I := lt i (succ (count q))
  let k := PrimeRemainderTwistOrdinal.twistIndex q d i
  have hI : naturalTerms.Holds I e := (holds_lt _ _ e).2 hi
  have stored : termValue j e = termValue k e :=
    naturalTerms_sound (Γ := [I]) (table_entry q d i Prf.hyp0) e (by simp [hI])
  let r := entry (block Q) k
  have fields : [j ≐ k] ⊢[PRAAx] fstT p ≐ fstT r ⋏ sndT p ≐ sndT r :=
    let hr := entry_congr (.eqRefl (block Q)) Prf.hyp0
    .andI (congrFst hr) (congrSnd hr)
  have hs : naturalTerms.Holds (j ≐ k) e := stored
  obtain ⟨hx,hy⟩ := naturalTerms_sound fields e (by simp [hs])
  refine ⟨stored.symm ▸ hj,χ,hprincipal,hχ,?_⟩
  exact matches_congr _ _ _ _ Q e _ hy hx h

def withOriginalCenter (data : Data) (s J : PTm 1) : Data :=
  withChartCenter data s J (table data.arithmetic.modulus data.arithmetic.twist)

theorem original_center_rounding (data : Data) (s J : PTm 1) (x : PTm n) :
    let g := withOriginalCenter data s J
    let T := table data.arithmetic.modulus data.arithmetic.twist
    let Z := scalarAt (center s data.arithmetic.modulus data.arithmetic.twist J T) x
    let a : ZT n := ⟨scalarAt g.centerPos x, scalarAt g.centerNeg x⟩
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] le (LeanProofs.IPRA.Foundations.GapDecision.zabs
      (ZT.ofNat (rawDen Z)*a-ZT.ofNat F*re (rawGaussian Z))) (rawDen Z) :=
  chart_center_rounding data s J (table data.arithmetic.modulus data.arithmetic.twist) x

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalCenter
