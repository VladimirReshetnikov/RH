import IPRADerivations.Foundations.StandardModel.RadixWords
import IPRADerivations.Combinatorics.Multinomial.ExponentWords
import IPRADerivations.Foundations.StandardModel.StandardSequence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-!
# The computed exponent order in the standard model

The retained radix words index all and only the homogeneous exponent
arrays, with each array occurring once.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthExponentReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations
open StandardArithmetic (eval_pw eval_mul eval_succ eval_eq_single holds_lt)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num)
open RadixWords (digits_of_list)
open StandardSequence (eval_entry)
export RadixWords (word_eq_of_digits)
open HeckeColengthExponentWords
  (letterCount variableCount degree blockDegree exponentWordValid exponentCount exponentWords
    exponentPosition exponentWordBound retained_exponent_bound retained_exponent_valid listed_exponent_word
    eval_block_degree holds_exponent_word_valid letterExponentRow letter_exponent_row_at eval_exponent_digit)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 370000

variable {k : ℕ}

/-- The degree-checked array indexed by original letter and variable. -/
abbrev HomogeneousExponents (N K n : ℕ) :=
  {a : Fin N → Fin K → ℕ // ∀ s, ∑ b, a s b = n}

/-- Read the numeric word at a retained original ordinal. -/
def wordAt (P : PTm k) (e : Fin k → ℕ) (i : Fin (termValue (exponentCount P) e)) : ℕ :=
  termValue (entry (exponentWords P) (num i.val)) e

private theorem word_at_lt (P : PTm k) (e : Fin k → ℕ) (i : Fin (termValue (exponentCount P) e)) :
    wordAt P e i < (termValue (degree P) e+2)^(termValue (letterCount P) e*termValue (variableCount P) e) := by
  have h := naturalTerms_sound (retained_exponent_bound
    (Γ := [lt (num i.val) (exponentCount P)]) P (num i.val) Prf.hyp0) e (by simp [holds_lt, eval_num, i.isLt])
  simpa only [wordAt, exponentWordBound, eval_pw, eval_mul, eval_succ] using (holds_lt _ _ e).1 h

private theorem word_at_strict (P : PTm k) (e : Fin k → ℕ) :
    StrictMono (wordAt P e) := by
  intro i j hij
  let x : PTm k := num i.val
  let y : PTm k := num j.val
  have proof : [lt y (exponentCount P), lt x y] ⊢[PRAAx]
      lt (entry (exponentWords P) x) (entry (exponentWords P) y) := by
    unfold exponentWords exponentCount
    exact FilteredEnumerationCode.increasing _ _ _ _ _ Prf.hyp1 Prf.hyp0
  exact (holds_lt _ _ e).1 (naturalTerms_sound proof e (by
    simp [x, y, holds_lt, eval_num, Fin.lt_def.mp hij, j.isLt]))

/-- Read each original exponent coordinate in the retained order. -/
noncomputable def retainedExponents (P : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (exponentCount P) e)) :
    HomogeneousExponents (termValue (letterCount P) e) (termValue (variableCount P) e) (termValue (degree P) e) where
  val := fun s b => (wordAt P e i / (termValue (degree P) e+2)^(b.val+
    termValue (variableCount P) e*s.val)) % (termValue (degree P) e+2)
  property := by
    have proof := retained_exponent_valid
      (Γ := [lt (num i.val) (exponentCount P)]) P (num i.val) Prf.hyp0
    have h := (holds_exponent_word_valid _ _ e).1
      (naturalTerms_sound proof e (by simp [holds_lt, eval_num, i.isLt]))
    intro s
    simpa only [eval_block_degree, eval_num, wordAt] using h s

private def exponentDigits {N K n : ℕ} (A : HomogeneousExponents N K n) : List ℕ :=
  List.ofFn fun z : Fin (N*K) =>
    let sb : Fin N × Fin K := finProdFinEquiv.symm z
    A.val sb.1 sb.2

private theorem exponent_digits_lt {N K n : ℕ} (A : HomogeneousExponents N K n) :
    ∀ x ∈ exponentDigits A, x < n+2 := by
  intro x hx
  obtain ⟨z,rfl⟩ := List.mem_ofFn.mp hx
  let sb : Fin N × Fin K := finProdFinEquiv.symm z
  have bound : A.val sb.1 sb.2 ≤ ∑ b : Fin K, A.val sb.1 b :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (A.val sb.1 b)) (Finset.mem_univ sb.2)
  rw [A.prop sb.1] at bound
  exact bound.trans_lt (by omega)

/-- Pack the actual exponent array in the native letter-major radix. -/
def packedExponentWord {N K n : ℕ} (A : HomogeneousExponents N K n) : ℕ :=
  Nat.ofDigits (n+2) (exponentDigits A)

theorem packed_exponent_word_lt {N K n : ℕ} (A : HomogeneousExponents N K n) :
    packedExponentWord A < (n+2)^(N*K) := by
  simpa only [packedExponentWord, exponentDigits, List.length_ofFn] using
    Nat.ofDigits_lt_base_pow_length (by omega : 1 < n+2) (exponent_digits_lt A)

theorem packed_exponent_word_digit {N K n : ℕ} (A : HomogeneousExponents N K n)
    (s : Fin N) (b : Fin K) :
    (packedExponentWord A / (n+2)^(b.val+K*s.val)) % (n+2) = A.val s b := by
  let z : Fin (N*K) := finProdFinEquiv (s,b)
  have h := digits_of_list (n+2) (by omega) (exponentDigits A) z.val
    (by simpa only [exponentDigits, List.length_ofFn] using z.isLt) (exponent_digits_lt A)
  change (Nat.ofDigits (n+2) (exponentDigits A) / (n+2)^z.val) % (n+2) = _
  rw [h]
  simp only [exponentDigits, List.getElem_ofFn]
  rw [show (⟨z.val,z.isLt⟩ : Fin (N*K)) = z from Fin.ext rfl]
  simp only [z, Equiv.symm_apply_apply]

/-- The generated exponent buffer reads exactly the original packed
homogeneous exponent array. -/
theorem read_letter_exponent_row (Q W : PTm k) (e : Fin k → ℕ)
    (A : HomogeneousExponents (termValue (letterCount Q) e) (termValue (variableCount Q) e)
      (termValue (degree Q) e)) (hW : termValue W e = packedExponentWord A)
    (s : Fin (termValue (letterCount Q) e)) (b : Fin (termValue (variableCount Q) e)) :
    termValue (entry (letterExponentRow Q W (num s.val)) (num b.val)) e = A.val s b := by
  have hb := (holds_lt (num b.val) (variableCount Q) e).2 (by simpa only [eval_num] using b.isLt)
  rw [eval_eq_single e hb (letter_exponent_row_at Q W (num s.val) (num b.val) Prf.hyp0),
    eval_exponent_digit, eval_num, eval_num, hW]
  exact packed_exponent_word_digit A s b

private theorem repack_retained (P : PTm k) (e : Fin k → ℕ) (i : Fin (termValue (exponentCount P) e)) :
    wordAt P e i = packedExponentWord (retainedExponents P e i) := by
  apply word_eq_of_digits (by omega) (word_at_lt P e i) (packed_exponent_word_lt (retainedExponents P e i))
  intro t
  obtain ⟨⟨s,b⟩, rfl⟩ := finProdFinEquiv.surjective t
  exact (packed_exponent_word_digit (retainedExponents P e i) s b).symm

private theorem retained_exponents_injective (P : PTm k) (e : Fin k → ℕ) :
    Function.Injective (retainedExponents P e) := by
  intro i j h
  apply (word_at_strict P e).injective
  rw [repack_retained P e i, repack_retained P e j, h]

private theorem retained_exponents_surjective (P : PTm k) (e : Fin k → ℕ) :
    Function.Surjective (retainedExponents P e) := by
  intro A
  let K := termValue (variableCount P) e
  let n := termValue (degree P) e
  let q := n+2
  let w := packedExponentWord A
  let W : PTm k := num w
  have hW : termValue W e = w := eval_num _ _
  have bound : naturalTerms.Holds (lt W (exponentWordBound P)) e :=
    (holds_lt _ _ e).2 (by
      simpa only [hW, exponentWordBound, eval_pw, eval_mul, eval_succ] using packed_exponent_word_lt A)
  have valid : naturalTerms.Holds (exponentWordValid P W) e := (holds_exponent_word_valid P W e).2 (by
    intro s
    rw [eval_block_degree, hW]
    simp only [eval_num]
    change (∑ b : Fin K, (w / q^(b.val+K*s.val)) % q) = n
    exact (Finset.sum_congr rfl fun b _ => packed_exponent_word_digit A s b).trans (A.prop s))
  have found := naturalTerms_sound (listed_exponent_word
    (Γ := [exponentWordValid P W, lt W (exponentWordBound P)]) P W Prf.hyp1 Prf.hyp0)
    e (by simp [bound, valid])
  let i : Fin (termValue (exponentCount P) e) :=
    ⟨termValue (exponentPosition P W) e, (holds_lt _ _ e).1 found.1⟩
  have same : wordAt P e i = w := by
    have look : termValue (entry (exponentWords P) (exponentPosition P W)) e = termValue W e := found.2
    simpa only [wordAt, i, eval_entry, eval_num, hW] using look
  refine ⟨i, Subtype.ext ?_⟩
  funext s b
  change (wordAt P e i / q^(b.val+K*s.val)) % q = _
  rw [same]
  exact packed_exponent_word_digit A s b

/-- The actual retained order gives a bijection with the original
homogeneous exponent arrays. -/
noncomputable def exponentEquiv (P : PTm k) (e : Fin k → ℕ) :
    Fin (termValue (exponentCount P) e) ≃
      HomogeneousExponents (termValue (letterCount P) e) (termValue (variableCount P) e) (termValue (degree P) e) :=
  Equiv.ofBijective (retainedExponents P e)
    ⟨retained_exponents_injective P e, retained_exponents_surjective P e⟩

/-- The retained code equals the native packing of the corresponding
array, at every original ordinal. -/
theorem retained_word_eq_packed (P : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (exponentCount P) e)) :
    wordAt P e i = packedExponentWord (exponentEquiv P e i) :=
  repack_retained P e i

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthExponentReading
