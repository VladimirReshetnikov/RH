import IPRADerivations.Algebra.FiniteSeries.CoordinateWordFold
import IPRADerivations.Algebra.FiniteSeries.EvaluationEntry
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! # Substituting an integral linear form into a rational vector series

At each address of total degree j take the jth power of the linear
form over the rational tensor, then multiply the selected vector by
the jth input coefficient. Only that coefficient needs clearing. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (pw_one_base)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearedSeries (p k b m d X A : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift d)) ⟶
    clearedTable (Syn.shift p) (Syn.shift k) (pw (Syn.shift b) (var 0)) (Syn.shift m)
      (entry (Syn.shift X) (var 0)) (entry (Syn.shift A) (var 0)))
ipra_subst clearedSeries [Syn.subst_shift,Syn.shift_subst,subst_clearedTable,subst_entry,pw]

theorem cleared_series_at {p k b m d X A i : PTm n}
    (h : Γ ⊢[PRAAx] clearedSeries p k b m d X A) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] clearedTable p k (pw b i) m (entry X i) (entry A i) := by
  ipra_elim h at i with [Common.lt_succ_of_le hi] using [clearedSeries,subst_clearedTable,subst_entry,pw]

private def linearData (T m d L Z X : PTm n) :=
  pairT (pairT (pairT T m) (pairT d L)) (pairT Z X)
ipra_subst linearData

private def linearBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  let j := quo (var 0) (wordBlock (fstT b) (sndT b))
  let P := rationalWordFold (var 1) (fstT a) (sndT a) (fstT b) (sndT b) j (fstT c)
  rationalProduct (fstT a) (sndT a) (entry (sndT c) j) (entry P (var 0))

def coordinateLinearEval (T m d L Z X : PTm n) :=
  sequence linearBody (wordLength d L) (linearData T m d L Z X)
ipra_subst coordinateLinearEval [subst_sequence,subst_wordLength,subst_linearData]

theorem coordinate_linear_at (T m d L Z X i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let j := quo i (wordBlock d L)
    Γ ⊢[PRAAx] entry (coordinateLinearEval T m d L Z X) i ≐
      rationalProduct T m (entry X j) (entry (rationalWordFold (var 1) T m d L j Z) i) := by
  intro j
  refine (sequence_decode linearBody hi).eqTrans ?_
  ipra_eval [linearBody,linearData,subst_rationalProduct,subst_entry,subst_rationalWordFold,quo,subst_wordBlock]

variable [Coefficients] [CoordinateCoefficients]

theorem cleared_linear_at {p k b m R S T d L Z H X A i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] lt R (pw (pw p k) m))
    (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hu : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m R S))
    (hz : Γ ⊢[PRAAx] clearedWords p k one m d L Z H)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) m d L one H)
    (hx : Γ ⊢[PRAAx] clearedSeries p k b m d X A) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] clearedTable p k (pw b (quo i (wordBlock d L))) m
      (entry (coordinateLinearEval T m d L Z X) i)
      (entry (evalJet (pw p k) m R S d (wordLength d L) H A) i) := by
  let j := quo i (wordBlock d L)
  refine cleared_table_congr (coordinate_linear_at _ _ _ _ _ _ _ hi)
    (eval_jet_linear_entry _ _ _ _ _ _ _ _ _ hq hm hr hz.andE₁ hom hi) ?_
  have h := cleared_words_at (cleared_word_power p k one m R S T d L j Z H hp ht hu hz) hi
  ipra_rw [pw_one_base] at h using [subst_clearedTable]
  have e := cleared_tensor_mul hp ht (cleared_series_at hx (word_degree_le d L i hi)) h
  ipra_rw [Common.mul_one_right] at e using [subst_clearedTable]
  exact e

theorem cleared_linear_eval {p k b m R S T d L Z H X A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] lt R (pw (pw p k) m))
    (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hu : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m R S))
    (hz : Γ ⊢[PRAAx] clearedWords p k one m d L Z H)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) m d L one H)
    (hx : Γ ⊢[PRAAx] clearedSeries p k b m d X A) :
    Γ ⊢[PRAAx] clearedWords p k b m d L (coordinateLinearEval T m d L Z X)
      (evalJet (pw p k) m R S d (wordLength d L) H A) := by
  refine .andI (taylor_at_support _ jetEntry _ _ _ _ _ _ _ _ _
    (word_mask_zero _ _) (word_support_closed _ _) hz.andE₁) ?_
  ipra_enter [hi] with [hp,hq,hm,hr,ht,hu,hz,hom,hx] using
    [subst_prime,subst_tensorModel,subst_clearedTable,subst_rationalBasis,subst_coeffUnit,
     subst_clearedWords,subst_wordHomogeneous,subst_clearedSeries,subst_coordinateLinearEval,
     subst_evalJet,subst_wordLength,pw]
  exact cleared_linear_at hp hq hm hr ht hu hz hom hx hi

#print axioms cleared_linear_eval
#print axioms cleared_series_at
#print axioms coordinate_linear_at
#print axioms cleared_linear_at

end LeanProofs.IPRA.Algebra.FiniteSeries
