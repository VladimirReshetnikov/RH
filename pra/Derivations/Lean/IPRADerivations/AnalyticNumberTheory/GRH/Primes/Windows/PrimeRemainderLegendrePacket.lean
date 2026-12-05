import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedExponentTables
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticCharacterReading
import IPRADerivations.Foundations.ConstantRadixPacking

/-! Pack the actual Legendre sign rows in the same exponent radix as
the generated nonprincipal character table. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLegendrePacket

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (value)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit)
open CharacterExponentValidity (digitValue digitValue_zero digitValue_one)
open CharacterRootObservation (rootValue)
open DirichletCharacter
open NonprincipalExponentCoefficient (TableMatches)
open RawCharacterCoverage (matches_iff_digit_value)
open RawCharacterVerifier (digits)
open RawExponentTableProgram (rawDigit rawTable rawBound totientT read_totientT read_rawDigit)
open StandardArithmetic (eval_add eval_mul eval_quo eval_succ eval_two holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def legendreDigit (d i : PTm n) : PTm n :=
  inst2 quadP i d+succ (quo (totientT d) two)*inst2 quadM i d

ipra_subst legendreDigit [subst_inst2,RawExponentTableProgram.subst_totientT,two]

private def legendreBody : PTm 2 := legendreDigit (var 1) (var 0)

def legendreRaw (d : PTm n) : PTm n :=
  packed legendreBody d d (succ (totientT d))

ipra_subst legendreRaw [LeanProofs.IPRA.Foundations.ConstantRadixPacking.subst_packed,
  RawExponentTableProgram.subst_totientT]

private theorem digit_bound (d i : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] le (legendreDigit d i) (totientT d) := by
  let h := totientT d
  let B := succ (quo h two)
  let p := inst2 quadP i d
  let m := inst2 quadM i d
  have hh : Γ ⊢[PRAAx] le one h :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos hd)
  have hB : Γ ⊢[PRAAx] le B h := Division.quo_lt_of_lt_mul (.eqRefl two)
    (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left h hh))
  have sign : Γ ⊢[PRAAx] le (p+m) one :=
    le_congr (qc_quad_split i d).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)
  have hBone : Γ ⊢[PRAAx] le one B := Common.one_le_succ _
  have small : Γ ⊢[PRAAx] le p (B*p) :=
    le_congr (one_mul p) (.eqRefl _) (mul_le_mul_right p hBone)
  have weight : Γ ⊢[PRAAx] le (p+B*m) (B*(p+m)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (B*m) small)
  exact le_trans weight (le_trans (le_congr (.eqRefl _) (Common.mul_one_right B) (mul_le_mul_left B sign)) hB)

private theorem packed_bounds (d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 legendreBody (var 0) (Syn.shift d)) (Syn.shift (succ (totientT d)))) := by
  refine .allI (.impI ?_)
  have e : Syn.shift (succ (totientT d)) = succ (totientT (Syn.shift d)) := by
    change Syn.subst _ (succ (totientT d)) = _
    rw [PTm.subst_succ,RawExponentTableProgram.subst_totientT]
    rfl
  rw [e]
  simpa only [legendreBody,inst2,subst_legendreDigit,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
    Common.lt_succ_of_le (digit_bound (Syn.shift d) (var 0) (Common.pos_shift hd).wk)

theorem raw_bound (d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] lt (legendreRaw d) (rawBound d (totientT d)) :=
  packed_lt legendreBody d d _ (packed_bounds d hd)

theorem raw_digit_at (d i : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] rawDigit (legendreRaw d) (totientT d) i ≐ legendreDigit d i := by
  simpa only [legendreBody,legendreRaw,rawDigit,inst2,subst_legendreDigit,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using
      packed_digit legendreBody d d (succ (totientT d)) i (packed_bounds d hd) hi

private theorem digitValue_half {h : ℕ} (hpos : 0 < h) (heven : h % 2 = 0) :
    digitValue h (h/2+1) = -1 := by
  have eh : ((h/2 : ℕ) : ℝ) = (h : ℝ)/2 := by
    have v : (h/2)*2 = h := by omega
    apply (eq_div_iff (by norm_num)).2
    exact_mod_cast v
  have e : (2*Real.pi*((h/2 : ℕ) : ℝ)/(h : ℝ)) = Real.pi := by
    rw [eh]
    field_simp [hpos.ne']
  rw [digitValue,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,rootValue,e,Complex.exp_pi_mul_I]

private theorem read_digit_matches (d i : PTm n) (e : Fin n → ℕ)
    (hp : Nat.Prime (termValue d e)) (hodd : termValue d e % 2 = 1) :
    digitValue (termValue (totientT d) e) (termValue (legendreDigit d i) e) =
      QuadraticCharacterReading.character (termValue d e) hp (termValue i e : ℕ) := by
  let H := termValue (totientT d) e
  let p := termValue (inst2 quadP i d) e
  let m := termValue (inst2 quadM i d) e
  have he : H = termValue d e - 1 := (read_totientT d e hp.pos).trans (Nat.totient_prime hp)
  have hpos : 0 < H := by rw [he]; exact Nat.sub_pos_of_lt hp.one_lt
  have hv : H % 2 = 0 := by omega
  have hb := naturalTerms_sound (Γ := []) (le_congr (qc_quad_split i d).eqSymm (.eqRefl _)
    (Common.eqb_le_one (gcd i d) one)) e (by simp)
  have bits : p+m ≤ 1 := by
    have := (holds_le (inst2 quadP i d+inst2 quadM i d) one e).1 hb
    simpa only [p,m,eval_add,show termValue (one : PTm n) e = 1 from rfl] using this
  have read : termValue (legendreDigit d i) e = p+(H/2+1)*m := by
    rw [legendreDigit,eval_add,eval_mul,eval_succ,eval_quo _ _ e (by rw [eval_two]; decide),eval_two]
  have exactChar := QuadraticCharacterReading.read_signed d i e hp
  change (p : ℂ) - (m : ℂ) = _ at exactChar
  rw [read,← exactChar]
  rcases (show (p = 0 ∧ m = 0) ∨ (p = 1 ∧ m = 0) ∨ (p = 0 ∧ m = 1) by omega) with
    ⟨hp0,hm0⟩ | ⟨hp0,hm0⟩ | ⟨hp0,hm0⟩
  · simp [hp0,hm0,digitValue_zero]
  · simp [hp0,hm0,digitValue_one]
  · simpa only [hp0,hm0,Nat.mul_one,Nat.zero_add,Nat.cast_zero,Nat.cast_one,zero_sub] using digitValue_half hpos hv

private theorem eval_pred (x : PTm n) (e : Fin n → ℕ) :
    termValue (pred x) e = (termValue x e).pred := by
  change value Sym.pred (fun i : Fin 1 => termValue (![x] i) e) = _
  have h : (fun i : Fin 1 => termValue (![x] i) e) = (fun _ => termValue x e) := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h]
  cases termValue x e <;> rfl

theorem raw_matches (d : PTm n) (e : Fin n → ℕ)
    (hp : Nat.Prime (termValue d e)) (hodd : termValue d e % 2 = 1) :
    TableMatches (rawTable (legendreRaw d) d (totientT d)) d (totientT d) e
      (QuadraticCharacterReading.character (termValue d e) hp) := by
  apply (matches_iff_digit_value _ _ _ _ _).2
  intro i hi
  let H := d ≐ succ (pred d)
  let I := lt (num i) d
  have hp' : naturalTerms.Holds H e := by
    change termValue d e = termValue (succ (pred d)) e
    rw [eval_succ,eval_pred]
    exact (Nat.succ_pred_eq_of_pos hp.pos).symm
  have hi' : naturalTerms.Holds I e := (holds_lt _ _ e).2 (by simpa only [eval_numeral] using hi)
  have hd := naturalTerms_sound (Γ := [I,H]) (raw_digit_at d (num i) Prf.hyp1 Prf.hyp0)
    e (by simp [hp',hi'])
  change termValue (rawDigit (legendreRaw d) (totientT d) (num i)) e = _ at hd
  rw [read_rawDigit,eval_numeral] at hd
  change digits (termValue (legendreRaw d) e) (termValue (totientT d) e) i =
    termValue (legendreDigit d (num i)) e at hd
  rw [hd]
  simpa only [eval_numeral] using (read_digit_matches d (num i) e hp hodd).symm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLegendrePacket
