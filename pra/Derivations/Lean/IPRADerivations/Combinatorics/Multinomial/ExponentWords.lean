import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.StandardModel.RadixWords
import IPRADerivations.Foundations.StandardModel.StandardFolds
import Mathlib.Data.Fintype.BigOperators
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Enumerate homogeneous exponent arrays by radix words

A word contains a block of exponents for each letter. Keep it exactly
when all blocks have the prescribed degree, in increasing order of the
letter-major radix encoding.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthExponentWords

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula formula_subst bit bit_subst bit_cases bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations
open StandardArithmetic (eval_sumF eval_succ eval_add eval_mul eval_var eval_shift holds_lt)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num)
open RadixWords (eval_digit)
open StandardFolds (eval_inst_num eval_inst2_num)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Parameters of the exponent enumeration in the same native order. -/
def exponentProfile (N K n : PTm k) : PTm k := pairT (pairT N K) n

abbrev letterCount (P : PTm k) : PTm k := fstT (fstT P)
abbrev variableCount (P : PTm k) : PTm k := sndT (fstT P)
abbrev degree (P : PTm k) : PTm k := sndT P

ipra_subst exponentProfile [subst_pairT]

/-- A digit at one original letter and variable. -/
def exponentDigit (P W s b : PTm k) : PTm k :=
  digit (succ (succ (degree P))) W (b + variableCount P*s)

ipra_subst exponentDigit [subst_digit, subst_fstT, subst_sndT]

theorem eval_exponent_digit (P W s b : PTm k) (e : Fin k → ℕ) :
    termValue (exponentDigit P W s b) e =
      (termValue W e / (termValue (degree P) e+2)^(termValue b e+
        termValue (variableCount P) e*termValue s e)) % (termValue (degree P) e+2) := by
  have pos : 0 < termValue (succ (succ (degree P))) e := by simp only [eval_succ]; omega
  rw [exponentDigit, eval_digit _ _ _ e pos, eval_add, eval_mul, eval_succ, eval_succ]

private def degreeData (P W s : PTm k) : PTm k := pairT P (pairT W s)

ipra_subst degreeData [subst_pairT]

private def degreeBody : PTm 2 :=
  exponentDigit (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Sum a prefix of the actual exponent digits of one letter. -/
def blockPrefixDegree (P W s b : PTm k) : PTm k :=
  ap2 (sumF degreeBody) b (degreeData P W s)

ipra_subst blockPrefixDegree [subst_ap2, subst_degreeData]

/-- The total degree of the actual exponent digits at a letter. -/
def blockDegree (P W s : PTm k) : PTm k :=
  blockPrefixDegree P W s (variableCount P)

ipra_subst blockDegree [subst_blockPrefixDegree, subst_fstT, subst_sndT]

private theorem degree_body_at (P W s b : PTm k) :
    Γ ⊢[PRAAx] inst2 degreeBody b (degreeData P W s) ≐ exponentDigit P W s b := by
  ipra_eval [degreeBody, degreeData, subst_exponentDigit]

/-- The row of exponents at a letter uses the same digit program as the degree sum. -/
def letterExponentRow (Q W s : PTm k) : PTm k :=
  sequence degreeBody (variableCount Q) (degreeData Q W s)

ipra_subst letterExponentRow [subst_sequence, subst_degreeData, subst_fstT, subst_sndT]

theorem letter_exponent_row_at (Q W s b : PTm k) (hb : Γ ⊢[PRAAx] lt b (variableCount Q)) :
    Γ ⊢[PRAAx] entry (letterExponentRow Q W s) b ≐ exponentDigit Q W s b :=
  (sequence_decode degreeBody hb).eqTrans (degree_body_at Q W s b)

/-- Splitting off the next original digit gives the exact prefix sum. -/
theorem block_prefix_degree_succ (P W s b : PTm k) :
    Γ ⊢[PRAAx] blockPrefixDegree P W s (succ b) ≐ blockPrefixDegree P W s b + exponentDigit P W s b :=
  (sum_succ' degreeBody b (degreeData P W s)).eqTrans (congrAdd (.eqRefl _) (degree_body_at P W s b))

/-- Every live prefix is bounded by the total degree of the same letter. -/
theorem block_prefix_degree_le (P W s b : PTm k) (hb : Γ ⊢[PRAAx] le b (variableCount P)) :
    Γ ⊢[PRAAx] le (blockPrefixDegree P W s b) (blockDegree P W s) := by
  have eq := (congrAp2 (sumF degreeBody) (eq_add_of_le hb) (.eqRefl (degreeData P W s))).eqTrans
    (sum_split degreeBody b (monus (variableCount P) b) (degreeData P W s))
  exact le_of_eq_add eq

/-- The evaluated prefix sums exactly the original digits below its width. -/
theorem eval_block_prefix_degree (P W s j : PTm k) (e : Fin k → ℕ) :
    termValue (blockPrefixDegree P W s j) e =
      ∑ b : Fin (termValue j e),
        (termValue W e / (termValue (degree P) e+2)^(b.val+
          termValue (variableCount P) e*termValue s e)) % (termValue (degree P) e+2) := by
  unfold blockPrefixDegree
  rw [eval_sumF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_inst2_num e (degree_body_at P W s (num b.val)), eval_exponent_digit, eval_num]

/-- The degree test sums the original native digits in the same block. -/
theorem eval_block_degree (P W s : PTm k) (e : Fin k → ℕ) :
    termValue (blockDegree P W s) e =
      ∑ b : Fin (termValue (variableCount P) e),
        (termValue W e / (termValue (degree P) e+2)^(b.val+
          termValue (variableCount P) e*termValue s e)) % (termValue (degree P) e+2) :=
  eval_block_prefix_degree P W s (variableCount P) e

private def wordSyntax (P W : PTm k) : BFm k :=
  .all (letterCount P) (.eq (blockDegree (Syn.shift P) (Syn.shift W) (var 0)) (Syn.shift (degree P)))

private theorem subst_wordSyntax {m : ℕ} (P W : PTm k) (σ : Fin k → PTm m) :
    (wordSyntax P W).subst σ = wordSyntax (Syn.subst σ P) (Syn.subst σ W) := by
  simp only [wordSyntax, BFm.subst, subst_fstT, subst_sndT, subst_blockDegree, Syn.subst_var, Syn.up_zero,
    BoundedFormulas.subst_up_shift']

/-- The actual source degree condition at all scheduled letters. -/
def exponentWordValid (P W : PTm k) : Fm PTm k := formula (wordSyntax P W)

private def checker : BFm 2 := wordSyntax (var 1) (var 0)
private def keepBody : PTm 2 := bit checker var

/-- The configured source word passes exactly when every letter has
the original required degree. -/
def exponentWordBit (P W : PTm k) : PTm k := bit checker ![W,P]

theorem exponent_word_reflect (P W : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (exponentWordBit P W ≐ one) (exponentWordValid P W) := by
  simpa only [exponentWordBit, exponentWordValid, checker, ← formula_subst, subst_wordSyntax,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using bounded_reflection checker ![W,P]

private theorem keep_at (P W : PTm k) : inst2 keepBody W P = exponentWordBit P W := by
  simp only [keepBody, exponentWordBit, inst2, bit_subst, Syn.subst_var]

/-- Exclusive bound for all full letter-major exponent words. -/
def exponentWordBound (P : PTm k) : PTm k :=
  pw (succ (succ (degree P))) (letterCount P * variableCount P)

/-- Number of original exponent words in the bounded enumeration. -/
def exponentCount (P : PTm k) : PTm k :=
  FilteredEnumerationCode.count keepBody (exponentWordBound P) P

/-- Actual increasing enumeration of the original exponent words. -/
def exponentWords (P : PTm k) : PTm k :=
  FilteredEnumerationCode.list keepBody (exponentWordBound P) P

def exponentPosition (P W : PTm k) : PTm k := FilteredEnumeration.rank keepBody W P

ipra_subst exponentWordBound [subst_fstT, subst_sndT]
ipra_subst exponentCount [FilteredEnumerationCode.subst_count, subst_exponentWordBound]
ipra_subst exponentWords [FilteredEnumerationCode.subst_list, subst_exponentWordBound]

theorem exponent_words_length (P : PTm k) :
    Γ ⊢[PRAAx] length (exponentWords P) ≐ exponentCount P :=
  FilteredEnumerationCode.list_length _ _ _

theorem retained_exponent_bound (P i : PTm k) (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) :
    Γ ⊢[PRAAx] lt (entry (exponentWords P) i) (exponentWordBound P) :=
  FilteredEnumerationCode.entry_bound _ _ _ _ hi

theorem retained_exponent_valid (P i : PTm k) (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) :
    Γ ⊢[PRAAx] exponentWordValid P (entry (exponentWords P) i) := by
  have on : Γ ⊢[PRAAx] neg (exponentWordBit P (entry (exponentWords P) i) ≐ zero) := by
    simpa only [keep_at, exponentWords] using
      FilteredEnumerationCode.entry_valid keepBody (exponentWordBound P) P i hi
  refine .orE (bit_cases checker ![entry (exponentWords P) i, P]) (.botE _ (.impE on.wk Prf.hyp0)) ?_
  exact (exponent_word_reflect P (entry (exponentWords P) i)).iffMp Prf.hyp0

/-- At each live letter the retained word has exactly the original
specified degree, with the actual digit summation. -/
theorem retained_exponent_degree_at (P i s : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) (hs : Γ ⊢[PRAAx] lt s (letterCount P)) :
    Γ ⊢[PRAAx] blockDegree P (entry (exponentWords P) i) s ≐ degree P := by
  have valid := retained_exponent_valid P i hi
  have rule : Γ ⊢[PRAAx] lt s (letterCount P) ⟶ (blockDegree P (entry (exponentWords P) i) s ≐ degree P) := by
    ipra_simpa_inst [exponentWordValid, wordSyntax, formula, Fm.subst_imp, Fm.subst_eq,
      subst_lt, subst_blockDegree] using Prf.allE s valid
  exact rule.impE hs

private theorem eval_shifted_block_degree (P W : PTm k) (e : Fin k → ℕ) (s : ℕ) :
    termValue (blockDegree P W (num s)) e =
      termValue (blockDegree (Syn.shift P) (Syn.shift W) (var 0)) (Fin.cases s e) := by
  rw [← eval_inst_num]
  simp only [subst_blockDegree, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]

/-- The object degree condition reads the actual letter sums in the
standard model, in both directions. -/
theorem holds_exponent_word_valid (P W : PTm k) (e : Fin k → ℕ) :
    naturalTerms.Holds (exponentWordValid P W) e ↔
      ∀ s : Fin (termValue (letterCount P) e),
        termValue (blockDegree P W (num s.val)) e = termValue (degree P) e := by
  change (∀ s : ℕ, naturalTerms.Holds (lt (var 0) (Syn.shift (letterCount P))) (Fin.cases s e) →
    termValue (blockDegree (Syn.shift P) (Syn.shift W) (var 0)) (Fin.cases s e) =
      termValue (Syn.shift (degree P)) (Fin.cases s e)) ↔ _
  simp only [holds_lt, eval_var, Fin.cases_zero, eval_shift, ← eval_shifted_block_degree]
  exact ⟨fun h s => h s.val s.isLt, fun h s hlt => h ⟨s,hlt⟩⟩

/-- Every in-range word with the original degrees is retained at its
computed ordinal. -/
theorem listed_exponent_word (P W : PTm k) (bound : Γ ⊢[PRAAx] lt W (exponentWordBound P))
    (valid : Γ ⊢[PRAAx] exponentWordValid P W) :
    Γ ⊢[PRAAx] lt (exponentPosition P W) (exponentCount P) ⋏ entry (exponentWords P) (exponentPosition P W) ≐ W := by
  apply FilteredEnumerationCode.listed keepBody (exponentWordBound P) P W bound
  rw [keep_at]
  have h := (exponent_word_reflect P W).iffMpr valid
  exact .impI (BoundedReflection.one_ne_zero _ (h.wk.eqSymm.eqTrans Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthExponentWords
