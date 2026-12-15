import IPRADerivations.Algebra.FiniteSeries.CoordinateWords
import IPRADerivations.Algebra.FiniteSeries.SupportPower

/-! # Constant packed word series over a rational algebra

Only the constant slot uses the given representative. All other slots
are cleared zero vectors regardless of their degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def constantVector : PTm 2 :=
  select (sg (var 0)) (sndT (var 1)) (rationalZero (fstT (var 1)))

def rationalWordConst (m d L X : PTm n) :=
  sequence constantVector (wordLength d L) (pairT m X)
ipra_subst rationalWordConst [subst_sequence,subst_wordLength]

theorem rational_word_const_at (m d L X i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (rationalWordConst m d L X) i ≐ select (sg i) X (rationalZero m) := by
  refine (sequence_decode constantVector hi).eqTrans ?_
  ipra_eval [constantVector,subst_select,sg,subst_rationalZero]

variable [Coefficients] [CoordinateCoefficients]

theorem cleared_word_const_at {p k b m d L X A i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] clearedTable p k one m X A)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] clearedTable p k (pw b (quo i (wordBlock d L))) m (entry (rationalWordConst m d L X) i)
      (entry (jetConst (pw p k) m (wordLength d L) A) i) := by
  refine cleared_table_congr (rational_word_const_at _ _ _ _ _ hi) (sequence_decode constantBody hi) ?_
  ipra_cases (zero_or_succ i) as [z,s] with [hp,hx]
  · ipra_rw [z,quo_zero,pw_zero,constant_zero,sg_zero] using
      [subst_clearedTable,subst_inst2,subst_select,sg,pw,quo]
    exact cleared_table_congr (select_zero _ _ _ (.eqRefl _)) (.eqRefl _) hx
  · ipra_rw [s,constant_succ,sg_succ] using [subst_clearedTable,subst_inst2,subst_select,sg,pw,quo]
    rw [coordinate_zero]
    exact cleared_table_congr (select_one _ _ _ (.eqRefl _)) (.eqRefl _) (cleared_zero _ _ _ _ _ hp)

theorem cleared_word_const (d L : PTm n) {p k b m X A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] clearedTable p k one m X A) :
    Γ ⊢[PRAAx] clearedWords p k b m d L (rationalWordConst m d L X)
      (jetConst (pw p k) m (wordLength d L) A) := by
  refine .andI (jet_support_const _ _ _ _ _ _ (word_mask_zero d L)) ?_
  ipra_enter [hi] with [hp,hx] using [subst_prime,subst_clearedTable,subst_rationalWordConst,
    subst_jetConst,subst_wordLength,pw]
  exact cleared_word_const_at hp hx hi

#print axioms rational_word_const_at
#print axioms cleared_word_const_at
#print axioms cleared_word_const

end LeanProofs.IPRA.Algebra.FiniteSeries
