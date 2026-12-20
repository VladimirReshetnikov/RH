import IPRADerivations.Combinatorics.Multinomial.ExponentWords
import IPRADerivations.AnalyticNumberTheory.Riemann.AggregateReading
import IPRADerivations.Foundations.StandardModel.StandardEuclideanReading
import Mathlib.Logic.Equiv.Fin.Basic
import IPRADerivations.Foundations.SequenceComposition

/-!
# Compute the original charged depth schedule

The Frobenius letters alternate from their initial parity. Each
exponent word is read with the variable coordinate varying fastest,
and each retained degree digit contributes at exactly the deep
positions of the original two-block parahoric.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthDepthSchedule

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RadixWords (eval_digit)
open LeanProofs.IPRA.Foundations.StandardFolds (eval_inst2_num)
open StandardArithmetic (eval_rem eval_quo eval_zero eval_two eval_succ eval_mul eval_sumF eval_monus
  eval_eq_single holds_lt)
open StandardEuclideanReading (eval_eqb)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Compare the alternating parity with the side of the original
threshold. The initial bit is one for an even first letter. -/
def deepBit (initial r s b : PTm k) : PTm k :=
  eqb (eqb (eqb (rem s two) zero) initial) (leBit r b)

ipra_subst deepBit [leBit, rem, subst_ap2]

private theorem eval_le_bit (r b : PTm k) (e : Fin k → ℕ) :
    termValue (leBit r b) e = if termValue r e ≤ termValue b e then 1 else 0 := by
  rw [leBit, eval_monus, eval_monus, eval_succ, eval_zero]
  split <;> omega

/-- The comparison uses the same alternating choice at every
natural letter position. -/
theorem eval_deep_bit (initial r s b : PTm k) (e : Fin k → ℕ) (hInitial : termValue initial e ≤ 1) :
    termValue (deepBit initial r s b) e =
      if (termValue s e % 2 = 0 ↔ termValue initial e = 1) ↔ termValue r e ≤ termValue b e
        then 1 else 0 := by
  unfold deepBit
  have ht : 0 < termValue (two : PTm k) e := by rw [eval_two]; decide
  simp only [eval_eqb, eval_rem s two e ht, eval_two, eval_zero, eval_le_bit]
  rcases (show termValue initial e = 0 ∨ termValue initial e = 1 by omega) with hi | hi <;>
    by_cases hs : termValue s e % 2 = 0 <;> by_cases hr : termValue r e ≤ termValue b e <;> simp [hs, hi, hr]

private def depthData (K r initial n W : PTm k) : PTm k :=
  pairT (pairT K r) (pairT (pairT initial n) W)

ipra_subst depthData [subst_pairT]

private def contribution (K r initial n W z : PTm k) : PTm k :=
  digit (succ (succ n)) W z * deepBit initial r (quo z K) (rem z K)

ipra_subst contribution [subst_digit, subst_deepBit, quo, rem, subst_ap2]

private def depthBody : PTm 2 :=
  contribution (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (sndT (sndT (var 1))) (var 0)

private theorem depth_body_at (K r initial n W z : PTm k) :
    Γ ⊢[PRAAx] inst2 depthBody z (depthData K r initial n W) ≐ contribution K r initial n W z := by
  ipra_eval [depthBody, depthData, subst_contribution]

/-- Sum the selected digits of one actual letter-major exponent word.
Its digit radix is the original degree plus two. -/
def depthFromWord (N K r initial n W : PTm k) : PTm k :=
  ap2 (sumF depthBody) (N*K) (depthData K r initial n W)

ipra_subst depthFromWord [subst_ap2, subst_depthData]

/-- Read the literal depth at the same native letter/variable address
`b + K*s`. All parameter terms are open. -/
theorem eval_depth_from_word (N K r initial n W : PTm k) (e : Fin k → ℕ)
    (hInitial : termValue initial e ≤ 1) :
    termValue (depthFromWord N K r initial n W) e =
      ∑ s : Fin (termValue N e), ∑ b : Fin (termValue K e),
        ((termValue W e / (termValue n e+2)^(b.val+termValue K e*s.val)) % (termValue n e+2)) *
          if (s.val % 2 = 0 ↔ termValue initial e = 1) ↔ termValue r e ≤ b.val then 1 else 0 := by
  unfold depthFromWord
  rw [eval_sumF, eval_mul, ← Fin.sum_univ_eq_sum_range]
  let index : Fin (termValue N e) × Fin (termValue K e) ≃ Fin (termValue N e * termValue K e) :=
    finProdFinEquiv
  rw [← index.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro b _
  let z := (index (s,b)).val
  have hK : 0 < termValue K e := Nat.zero_lt_of_lt b.isLt
  have hz : z = b.val + termValue K e*s.val := rfl
  have hdiv : z / termValue K e = s.val := by
    rw [hz, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
  have hmod : z % termValue K e = b.val := by
    rw [hz, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  have hRadix : 0 < termValue (succ (succ n)) e := by simp only [eval_succ]; omega
  change termValue depthBody ![z, termValue (depthData K r initial n W) e] = _
  rw [eval_inst2_num e (depth_body_at K r initial n W (num z)), contribution, eval_mul,
    eval_digit _ _ _ e hRadix,
    eval_deep_bit _ _ _ _ e hInitial, eval_quo _ _ e hK, eval_rem _ _ e hK, eval_num,
    eval_succ, eval_succ, hdiv, hmod, hz]

private def scheduleData (N K r initial n W : PTm k) : PTm k :=
  pairT (pairT N K) (pairT (pairT r initial) (pairT n W))

ipra_subst scheduleData [subst_pairT]

private def scheduledDepth (N K r initial n W t : PTm k) : PTm k :=
  depthFromWord N K r initial n (entry W t)

ipra_subst scheduledDepth [subst_depthFromWord, subst_entry]

private def scheduleBody : PTm 2 :=
  scheduledDepth (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- Generate all literal diagonal exponents from the indexed
exponent words, rather than receiving the depths separately. -/
def computedDepths (E N K r initial n W : PTm k) : PTm k :=
  sequence scheduleBody E (scheduleData N K r initial n W)

ipra_subst computedDepths [subst_sequence, subst_scheduleData]

/-- The object program returns the depth of the actual indexed
exponent word at every live position. -/
theorem computed_depths_at (E N K r initial n W t : PTm k) (ht : Γ ⊢[PRAAx] lt t E) :
    Γ ⊢[PRAAx] entry (computedDepths E N K r initial n W) t ≐
      depthFromWord N K r initial n (entry W t) := by
  refine (sequence_decode scheduleBody ht).eqTrans ?_
  change Γ ⊢[PRAAx] _ ≐ scheduledDepth N K r initial n W t
  ipra_eval [scheduleBody, scheduleData, subst_scheduledDepth]

/-- A live position reads the result of the actual exponent-word
computation in the standard model. -/
theorem eval_computed_depths_at (E N K r initial n W : PTm k) (e : Fin k → ℕ)
    (t : Fin (termValue E e)) :
    termValue (entry (computedDepths E N K r initial n W) (num t.val)) e =
      termValue (depthFromWord N K r initial n (entry W (num t.val))) e :=
  eval_eq_single e ((holds_lt _ _ e).2 (by simpa only [eval_num] using t.isLt))
    (computed_depths_at E N K r initial n W (num t.val) Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthDepthSchedule

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthExponentWords

open_ipra exports
open HeckeColengthDepthSchedule (computedDepths subst_computedDepths)

variable {k : ℕ}

/-- Compute the actual depth sequence of the retained original words
using only the initial letter parity and the parahoric cut. -/
def retainedDepths (P cut initial : PTm k) : PTm k :=
  computedDepths (exponentCount P) (letterCount P) (variableCount P) cut initial (degree P) (exponentWords P)

ipra_subst retainedDepths [subst_computedDepths, subst_exponentCount, subst_exponentWords, subst_fstT, subst_sndT]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthExponentWords
