import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedExponentTables
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterRawExponentVectors
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.AnalyticNumberTheory.Sieve.QuadraticForms.SievePairSum

/-!
# Change the level of an exact exponent packet

The target code is computed from the actual source table. For a unit at
the target modulus, scale the source exponent to the target totient and
store its successor. The remaining target entries vanish. Rank in the
retained list selects the corresponding generated packet.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacket

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed weighted_digit_body_at packed_lt packed_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open DirichletCharacter
open StandardArithmetic (eval_succ eval_mul eval_pw eval_monus eval_quo eval_rem eval_sumF eval_inst2
  eval_eq_single holds_lt)
open StandardEuclideanReading (eval_gcd eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open NonprincipalExponentCoefficient (TableMatches)
open CharacterRootObservation (rootValue)
open CharacterExponentValidity (digitValue)
open CharacterRawExponentVectors (encodeRaw encodeRaw_spec)
open RawCharacterVerifier (digits read_validityBit)
open RawCharacterCoverage (matches_iff_digit_value validityBit_iff_exists_matching)
open RawExponentTableProgram (totientT rawBound rawTable rawTable_entry read_totientT read_rawBound)
open GeneratedExponentTables (block count retention indexOfRaw indexOfRaw_lookup read_retention block_entry
  matches_congr)
open scoped Fm BigOperators

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The induced character reads the original value at each target unit. -/
theorem changeLevel_nat_unit {q Q i : ℕ} (h : q ∣ Q) (χ : DirichletCharacter ℂ q)
    (hi : IsUnit (i : ZMod Q)) :
    changeLevel h χ (i : ℕ) = χ (i % q : ℕ) := by
  rw [← hi.unit_spec, changeLevel_eq_cast_of_dvd χ h hi.unit, hi.unit_spec, ZMod.cast_natCast h, ZMod.natCast_mod]

/-- Scaling the exponent by the ratio of orders preserves its complex phase. -/
theorem rootValue_scale_of_dvd {h H : ℕ} (hpos : 0 < h) (Hpos : 0 < H)
    (hdiv : h ∣ H) (r : ℕ) : rootValue H (r*(H/h)) = rootValue h r := by
  rw [rootValue,rootValue,_root_.mul_div_assoc,_root_.mul_div_assoc,show ((r*(H/h) : ℕ) : ℝ)/(H : ℝ) = (r : ℝ)/(h : ℝ) by
    rw [div_eq_div_iff (by exact_mod_cast Hpos.ne') (by exact_mod_cast hpos.ne'),
      Nat.cast_mul,_root_.mul_assoc,show ((H/h : ℕ) : ℝ)*(h : ℝ) = H by exact_mod_cast Nat.div_mul_cancel hdiv]]

/-- One lifted digit, reading the source table at the reduction modulo q. -/
def liftDigit (C q Q i : PTm n) : PTm n :=
  eqb (gcd i Q) one *
    succ (monus (entry C (rem i q)) one * quo (totientT Q) (totientT q))

private def liftData (C q Q : PTm n) : PTm n := pairT C (pairT q Q)

private def liftDigitBody : PTm 2 :=
  let C := fstT (var 1)
  let p := sndT (var 1)
  liftDigit C (fstT p) (sndT p) (var 0)

/-- Sum the place values of the target vector in base φ(Q)+1. -/
def liftRaw (C q Q : PTm n) : PTm n := packed liftDigitBody Q (liftData C q Q) (succ (totientT Q))

ipra_subst liftRaw [subst_packed,liftData]

theorem subst_liftDigit {m : ℕ} (σ : Fin n → PTm m) (C q Q i : PTm n) :
    Syn.subst σ (liftDigit C q Q i) =
      liftDigit (Syn.subst σ C) (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ i) := by
  simp only [liftDigit,PTm.subst_mul,subst_eqb,subst_gcd',ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero,PTm.subst_monus,subst_entry,rem,quo,subst_ap2,
    RawExponentTableProgram.subst_totientT]

private theorem liftDigitBody_at (C q Q i : PTm n) :
    Γ ⊢[PRAAx] inst2 liftDigitBody i (liftData C q Q) ≐ liftDigit C q Q i := by
  have hp : Γ ⊢[PRAAx] sndT (pairT C (pairT q Q)) ≐ pairT q Q := snd_pair _ _
  simp only [liftDigitBody,inst2,subst_liftDigit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,liftData]
  ipra_congr (liftDigit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair C (pairT q Q),hp.fstE,hp.sndE,.eqRefl i] using [subst_liftDigit]

/-- Equality of the computed lifted digits at all target indices gives
equality of their packed raw codes, independently of the source levels. -/
theorem liftRaw_congr_digits (C D q M Q : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      liftDigit (Syn.shift C) (Syn.shift q) (Syn.shift Q) (var 0) ≐
        liftDigit (Syn.shift D) (Syn.shift M) (Syn.shift Q) (var 0))) :
    Γ ⊢[PRAAx] liftRaw C q Q ≐ liftRaw D M Q := by
  let K := succ (totientT Q)
  refine sum_congr_bounded _ _ (pairT K (liftData C q Q)) (pairT K (liftData D M Q)) Q (.allI (.impI ?_))
  let sh : PTm n → PTm (n+1) := Syn.shift; let j : PTm (n+1) := var 0; let Δ := lt j (sh Q) :: Γ.map Fm.shift
  simpa only [sh,j,Δ,Syn.shift,subst_pairT,liftData] using
    ((weighted_digit_body_at (Γ := Δ) liftDigitBody j (liftData (sh C) (sh q) (sh Q)) (sh K)).eqTrans
      (congrMul (liftDigitBody_at (sh C) (sh q) (sh Q) j) (.eqRefl _))).eqTrans
      ((congrMul (.impE h.allOpen.wk Prf.hyp0) (.eqRefl _)).eqTrans
        ((weighted_digit_body_at (Γ := Δ) liftDigitBody j (liftData (sh D) (sh M) (sh Q)) (sh K)).eqTrans
          (congrMul (liftDigitBody_at (sh D) (sh M) (sh Q) j) (.eqRefl _))).eqSymm)

/-- Every target digit fits in its radix. -/
def liftDigitsBounded (C q Q : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶
    lt (liftDigit (Syn.shift C) (Syn.shift q) (Syn.shift Q) (var 0))
      (Syn.shift (succ (totientT Q))))

private theorem body_bounded (C q Q : PTm n) (hd : Γ ⊢[PRAAx] liftDigitsBounded C q Q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      lt (inst2 liftDigitBody (var 0) (Syn.shift (liftData C q Q)))
        (Syn.shift (succ (totientT Q)))) := by
  refine .allI (.impI ?_)
  rw [liftData,shift_pairT,shift_pairT]
  exact lt_congr (liftDigitBody_at _ _ _ _).eqSymm (.eqRefl _)
    (.impE hd.allOpen.wk Prf.hyp0)

/-- The computed raw vector has its object width under the digit bound. -/
theorem liftRaw_bounded (C q Q : PTm n) (hd : Γ ⊢[PRAAx] liftDigitsBounded C q Q) :
    Γ ⊢[PRAAx] lt (liftRaw C q Q) (rawBound Q (totientT Q)) :=
  packed_lt liftDigitBody Q _ _ (body_bounded C q Q hd)

/-- The actual target table reads back the computed digit at every live index. -/
theorem liftRaw_table_entry (C q Q i : PTm n) (hd : Γ ⊢[PRAAx] liftDigitsBounded C q Q)
    (hi : Γ ⊢[PRAAx] lt i Q) :
    Γ ⊢[PRAAx] entry (rawTable (liftRaw C q Q) Q (totientT Q)) i ≐ liftDigit C q Q i :=
  (rawTable_entry _ _ _ _ hi).eqTrans
    ((packed_digit liftDigitBody Q _ (succ (totientT Q)) i (body_bounded C q Q hd) hi).eqTrans (liftDigitBody_at C q Q i))

private theorem read_source_digit (C q i : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    termValue (entry C (rem i q)) e =
      termValue (entry C (num (termValue i e % termValue q e))) e :=
  eval_eq_single (A := rem i q ≐ num (termValue i e % termValue q e)) e
    (show termValue (rem i q) e = termValue (num (termValue i e % termValue q e)) e by rw [eval_rem _ _ _ hq,eval_numeral])
    (entry_congr (.eqRefl C) Prf.hyp0)

/-- The exact natural reading of the executable target digit. -/
theorem read_liftDigit (C q Q i : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hQ : 0 < termValue Q e) :
    termValue (liftDigit C q Q i) e =
      if (termValue i e).Coprime (termValue Q e) then
        (termValue (entry C (num (termValue i e % termValue q e))) e-1) *
          ((termValue Q e).totient/(termValue q e).totient)+1 else 0 := by
  simp only [liftDigit,eval_mul,eval_eqb,eval_gcd _ _ _ hQ,eval_succ,eval_monus,
    eval_quo _ _ _ (by rw [read_totientT _ _ hq]; exact Nat.totient_pos.2 hq),
    read_totientT _ _ hq,read_totientT _ _ hQ,read_source_digit _ _ _ _ hq,
    show termValue (one : PTm n) e = 1 from rfl]
  by_cases hu : (termValue i e).gcd (termValue Q e) = 1 <;> simp [Nat.Coprime,hu]

private theorem encodeRaw_eq_sum (B : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    encodeRaw B d = ∑ i : Fin k, d i * B ^ i.val := by
  induction k with
  | zero => simp [encodeRaw]
  | succ k ih =>
    rw [encodeRaw,Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    exact congrArg (d 0 + ·) (Finset.sum_congr rfl fun i _ => by ring)

private theorem read_liftRaw_encode (C q Q : PTm n) (e : Fin n → ℕ) :
    termValue (liftRaw C q Q) e =
      encodeRaw (termValue (totientT Q) e+1)
        (fun i : Fin (termValue Q e) => termValue (liftDigit C q Q (num i.val)) e) := by
  rw [liftRaw,packed,eval_sumF,← Fin.sum_univ_eq_sum_range,encodeRaw_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := StandardArithmetic.eval_eq e ((weighted_digit_body_at (Γ := []) liftDigitBody (num i.val) (liftData C q Q)
    (succ (totientT Q))).eqTrans (congrMul (liftDigitBody_at C q Q (num i.val)) (.eqRefl _)))
  rwa [eval_inst2,eval_numeral,eval_mul,eval_pw,eval_succ,eval_numeral] at h

/-- The computed vector has the full target width and decodes to the
calculated digits whenever each digit fits in the target radix. -/
theorem read_liftRaw (C q Q : PTm n) (e : Fin n → ℕ)
    (hd : ∀ i < termValue Q e, termValue (liftDigit C q Q (num i)) e ≤ termValue (totientT Q) e) :
    termValue (liftRaw C q Q) e < termValue (rawBound Q (totientT Q)) e ∧
      ∀ i < termValue Q e, digits (termValue (liftRaw C q Q) e) (termValue (totientT Q) e) i =
        termValue (liftDigit C q Q (num i)) e := by
  rw [read_rawBound,read_liftRaw_encode]
  obtain ⟨h1,h2⟩ := encodeRaw_spec (Nat.succ_pos (termValue (totientT Q) e))
    (fun i : Fin (termValue Q e) => termValue (liftDigit C q Q (num i.val)) e)
    (fun i => Nat.lt_succ_of_le (hd i.val i.isLt))
  exact ⟨h1,fun i hi => h2 ⟨i,hi⟩⟩

/-- A lifted digit fits the target radix and represents the changed
character at that residue. The premise concerns the original table. -/
theorem liftDigit_matches (C q Q : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] [NeZero (termValue Q e)]
    (hdiv : termValue q e ∣ termValue Q e) (χ : DirichletCharacter ℂ (termValue q e))
    (hm : TableMatches C q (totientT q) e χ) (i : ℕ) :
    let d := termValue (liftDigit C q Q (num i)) e
    d ≤ termValue (totientT Q) e ∧
      changeLevel hdiv χ (i : ℕ) = digitValue (termValue (totientT Q) e) d := by
  let q₀ := termValue q e; let Q₀ := termValue Q e; let h := q₀.totient; let H := Q₀.totient
  let d := termValue (liftDigit C q Q (num i)) e; let a := termValue (entry C (num (i % q₀))) e
  have hq : 0 < q₀ := NeZero.pos _; have hQ : 0 < Q₀ := NeZero.pos _
  have hh : 0 < h := Nat.totient_pos.2 hq; have hH : 0 < H := Nat.totient_pos.2 hQ
  have hφ : h ∣ H := Nat.totient_dvd_of_dvd hdiv
  have hd : d = if i.Coprime Q₀ then (a-1)*(H/h)+1 else 0 := by
    simpa only [eval_numeral] using read_liftDigit C q Q (num i) e hq hQ
  change d ≤ _ ∧ changeLevel hdiv χ (i : ℕ) = digitValue _ d
  rw [read_totientT _ _ hQ]
  by_cases hu : i.Coprime Q₀
  · rw [if_pos hu] at hd
    have hU := (ZMod.isUnit_iff_coprime i Q₀).2 hu
    have he := changeLevel_nat_unit hdiv χ hU
    have hs := hm (i % q₀) (Nat.mod_lt _ hq)
    change (a = 0 ∧ χ (i % q₀ : ℕ) = 0) ∨
      (0 < a ∧ a ≤ termValue (totientT q) e ∧ χ (i % q₀ : ℕ) = rootValue _ (a-1)) at hs
    rw [read_totientT _ _ hq] at hs
    obtain ⟨ha,ha',ha₀⟩ := hs.resolve_left (fun hz => (he ▸ MulChar.apply_ne_zero_iff.2 hU) hz.2)
    have hl : (a-1)*(H/h) < H := (Nat.mul_lt_mul_of_pos_right (by dsimp only [h,q₀]; omega)
      (Nat.div_pos (Nat.le_of_dvd hH hφ) hh)).trans_eq ((Nat.mul_comm _ _).trans (Nat.div_mul_cancel hφ))
    refine ⟨by rw [hd]; dsimp only [H,h,Q₀,q₀] at hl ⊢; omega,?_⟩
    rw [hd,digitValue,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,rootValue_scale_of_dvd hh hH hφ,he,ha₀]
  · rw [if_neg hu] at hd
    exact ⟨by simp [hd],by rw [hd,CharacterExponentValidity.digitValue_zero]
                           exact MulChar.map_nonunit _ (fun h => hu ((ZMod.isUnit_iff_coprime i Q₀).1 h))⟩

/-- The actual raw code has the target width and its packed table matches
the changed character. -/
theorem liftRaw_matches (C q Q : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] [NeZero (termValue Q e)]
    (hdiv : termValue q e ∣ termValue Q e) (χ : DirichletCharacter ℂ (termValue q e))
    (hm : TableMatches C q (totientT q) e χ) :
    termValue (liftRaw C q Q) e < termValue (rawBound Q (totientT Q)) e ∧
      TableMatches (rawTable (liftRaw C q Q) Q (totientT Q)) Q (totientT Q) e (changeLevel hdiv χ) := by
  obtain ⟨hb,hd⟩ := read_liftRaw C q Q e (fun i _ => (liftDigit_matches C q Q e hdiv χ hm i).1)
  exact ⟨hb,(matches_iff_digit_value _ _ _ _ _).2 fun i hi => hd i hi ▸ (liftDigit_matches C q Q e hdiv χ hm i).2⟩

/-- The computed packet index for a source table at level q. -/
def liftIndex (C q Q : PTm n) : PTm n := indexOfRaw Q (liftRaw C q Q)

/-- At actual object inputs, a bounded retained lift is located at its
computed index and the returned packet stores the computed raw table. -/
theorem liftIndex_lookup (C q Q : PTm n)
    (hb : Γ ⊢[PRAAx] lt (liftRaw C q Q) (rawBound Q (totientT Q)))
    (hk : Γ ⊢[PRAAx] neg (retention Q (liftRaw C q Q) ≐ zero)) :
    Γ ⊢[PRAAx] lt (liftIndex C q Q) (count Q) ⋏
      entry (block Q) (liftIndex C q Q) ≐ pairT (totientT Q) (rawTable (liftRaw C q Q) Q (totientT Q)) := by
  have h := indexOfRaw_lookup Q (liftRaw C q Q) hb hk
  refine .andI h.andE₁ ((block_entry Q (liftIndex C q Q) h.andE₁).eqTrans (congrPairT (.eqRefl _) ?_))
  ipra_congr (rawTable (var 0) (var 1) (var 2) : PTm 3) with [h.andE₂,.eqRefl Q,.eqRefl (totientT Q)] using [liftIndex]

private theorem read_liftIndex_fields (C q Q : PTm n) (e : Fin n → ℕ)
    (hb : termValue (liftRaw C q Q) e < termValue (rawBound Q (totientT Q)) e)
    (hk : termValue (retention Q (liftRaw C q Q)) e ≠ 0) :
    let p := entry (block Q) (liftIndex C q Q)
    termValue (liftIndex C q Q) e < termValue (count Q) e ∧
      termValue (fstT p) e = termValue (totientT Q) e ∧
      termValue (sndT p) e = termValue (rawTable (liftRaw C q Q) Q (totientT Q)) e := by
  let B := lt (liftRaw C q Q) (rawBound Q (totientT Q))
  let K := neg (retention Q (liftRaw C q Q) ≐ zero); let p := entry (block Q) (liftIndex C q Q)
  have he := liftIndex_lookup (Γ := [K,B]) C q Q Prf.hyp1 Prf.hyp0
  have hs := naturalTerms_sound
    (.andI he.andE₁ (.andI ((congrFst he.andE₂).eqTrans (fst_pair _ _))
      ((congrSnd he.andE₂).eqTrans (snd_pair _ _))) : [K,B] ⊢[PRAAx]
      lt (liftIndex C q Q) (count Q) ⋏ fstT p ≐ totientT Q ⋏ sndT p ≐ rawTable (liftRaw C q Q) Q (totientT Q))
    e (by intro φ hφ; rcases List.mem_cons.1 hφ with rfl | hφ; · exact hk
          · rw [List.mem_singleton.1 hφ]; exact (holds_lt _ _ e).2 hb)
  exact ⟨(holds_lt _ _ e).1 hs.1,hs.2⟩

/-- Under the interpretation of the source table, the computed rank is
live and its actual packet matches the induced nonprincipal character. -/
theorem liftIndex_matches (C q Q : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] [NeZero (termValue Q e)]
    (hdiv : termValue q e ∣ termValue Q e) (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hm : TableMatches C q (totientT q) e χ) :
    let p := entry (block Q) (liftIndex C q Q)
    termValue (liftIndex C q Q) e < termValue (count Q) e ∧
      TableMatches (sndT p) Q (fstT p) e (changeLevel hdiv χ) := by
  have hQ := NeZero.pos (termValue Q e)
  have hh : 0 < termValue (totientT Q) e := by rw [read_totientT _ _ hQ]; exact Nat.totient_pos.2 hQ
  obtain ⟨hb,ht⟩ := liftRaw_matches C q Q e hdiv χ hm
  obtain ⟨hi,hOrder,hTable⟩ := read_liftIndex_fields C q Q e hb
    ((read_retention Q (liftRaw C q Q) e hQ).2 ((read_validityBit _ _ _ e hQ hh).1
      ((validityBit_iff_exists_matching (liftRaw C q Q) Q (totientT Q) e hh).2
        ⟨changeLevel hdiv χ,hχ ∘ (changeLevel_eq_one_iff hdiv).1,ht⟩)))
  exact ⟨hi,matches_congr _ _ _ _ Q e (changeLevel hdiv χ) hTable hOrder ht⟩

/-- Compute the target raw code directly from the packet at the source index. -/
def changedRaw (q Q i : PTm n) : PTm n := liftRaw (sndT (entry (block q) i)) q Q

/-- Compute the target index directly from the packet at the source index. -/
def changedIndex (q Q i : PTm n) : PTm n := indexOfRaw Q (changedRaw q Q i)

/-- Select the actual target packet from the source packet's lifted code. -/
theorem changedIndex_lookup (q Q i : PTm n)
    (hd : Γ ⊢[PRAAx] liftDigitsBounded (sndT (entry (block q) i)) q Q)
    (hk : Γ ⊢[PRAAx] neg (retention Q (changedRaw q Q i) ≐ zero)) :
    Γ ⊢[PRAAx] lt (changedIndex q Q i) (count Q) ⋏
      entry (block Q) (changedIndex q Q i) ≐ pairT (totientT Q) (rawTable (changedRaw q Q i) Q (totientT Q)) :=
  liftIndex_lookup _ q Q (liftRaw_bounded _ q Q hd) hk

/-- At every live residue the selected target table stores the lifted source digit. -/
theorem changedIndex_digit (q Q i r : PTm n)
    (hd : Γ ⊢[PRAAx] liftDigitsBounded (sndT (entry (block q) i)) q Q)
    (hk : Γ ⊢[PRAAx] neg (retention Q (changedRaw q Q i) ≐ zero))
    (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] entry (sndT (entry (block Q) (changedIndex q Q i))) r ≐
      liftDigit (sndT (entry (block q) i)) q Q r :=
  (entry_congr ((congrSnd (changedIndex_lookup q Q i hd hk).andE₂).eqTrans (snd_pair _ _)) (.eqRefl r)).eqTrans
    (liftRaw_table_entry _ q Q r hd hr)

/-- The changed-level selector reads the supplied live source packet, and
the generated packet at the computed target index matches the induced character. -/
theorem changedIndex_matches (q Q i : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] [NeZero (termValue Q e)]
    (hdiv : termValue q e ∣ termValue Q e) (hi : termValue i e < termValue (count q) e)
    (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hm : let p := entry (block q) i
      TableMatches (sndT p) q (fstT p) e χ) :
    let p := entry (block Q) (changedIndex q Q i)
    termValue (changedIndex q Q i) e < termValue (count Q) e ∧
      TableMatches (sndT p) Q (fstT p) e (changeLevel hdiv χ) :=
  liftIndex_matches (sndT (entry (block q) i)) q Q e hdiv χ hχ
    (matches_congr _ _ _ _ q e χ rfl
      (eval_eq_single e ((holds_lt _ _ e).2 hi) ((congrFst (block_entry q i Prf.hyp0)).eqTrans (fst_pair _ _))).symm hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacket
