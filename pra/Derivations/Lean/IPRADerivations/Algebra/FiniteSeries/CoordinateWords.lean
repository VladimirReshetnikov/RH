import IPRADerivations.Algebra.FiniteSeries.CoordinateTensor
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution
import IPRADerivations.Algebra.FiniteSeries.WordDegreeBounds

/-! # Denominator clearing on a diagonal of a packed word product

Use b^j as the clearing factor at degree j. The base b is independent
of the prime p, so b = 1 also covers integral series.
The degree of a valid term is the quotient by the block width. Mask the
two input addresses before multiplying. A pair outside the support gives
zero even when addition would carry across a block boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalWordPair (T m d L X Y j i : PTm n) :=
  let u := monus j i
  select (eqb (inst2 wordMask i (pairT d L)) zero) (rationalZero m)
    (select (eqb (inst2 wordMask u (pairT d L)) zero) (rationalZero m)
      (rationalProduct T m (entry X i) (entry Y u)))
ipra_subst rationalWordPair [subst_select,subst_eqb,subst_inst2,subst_rationalZero,
  subst_rationalProduct,subst_entry]

variable [Coefficients]

def clearedWords (p k b m d L X A : PTm n) :=
  jetSupport wordMask (pairT d L) (pw p k) m (wordLength d L) A ⋏
  Fm.all (lt (var 0) (wordLength (Syn.shift d) (Syn.shift L)) ⟶
    clearedTable (Syn.shift p) (Syn.shift k)
      (pw (Syn.shift b) (quo (var 0) (wordBlock (Syn.shift d) (Syn.shift L))))
      (Syn.shift m) (entry (Syn.shift X) (var 0)) (entry (Syn.shift A) (var 0)))
omit [Coefficients] in
ipra_subst clearedWords [subst_jetSupport,subst_wordLength,subst_clearedTable,subst_entry,
  subst_wordBlock,quo,pw,Syn.subst_shift,Syn.shift_subst]

theorem cleared_words_at {p k b m d L X A i : PTm n}
    (h : Γ ⊢[PRAAx] clearedWords p k b m d L X A) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] clearedTable p k (pw b (quo i (wordBlock d L))) m (entry X i) (entry A i) := by
  ipra_elim h.andE₂ at i with [hi] using [subst_wordLength,subst_clearedTable,subst_entry,subst_wordBlock,quo,pw]

theorem cleared_word_pair [CoordinateCoefficients] {p k b m R S T d L X Y A B j i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hx : Γ ⊢[PRAAx] clearedWords p k b m d L X A)
    (hy : Γ ⊢[PRAAx] clearedWords p k b m d L Y B)
    (hj : Γ ⊢[PRAAx] lt j (wordLength d L)) (hi : Γ ⊢[PRAAx] lt i (succ j)) :
    Γ ⊢[PRAAx] clearedTable p k (pw b (quo j (wordBlock d L))) m
      (rationalWordPair T m d L X Y j i) (convolutionPair (pw p k) m R S A B j i) := by
  have left := lt_of_le_of_lt (Common.le_of_lt_succ hi) hj
  have right := lt_of_le_of_lt (Common.monus_le_self j i) hj
  unfold rationalWordPair convolutionPair
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d L)) zero) as [li,lo]
    with [hp,ht,hx,hy,hj,hi,left,right]
  · refine cleared_table_congr (select_one _ _ _ (eqb_of_eq li)) (.eqRefl _) ?_
    ipra_cases (eq_or_ne (inst2 wordMask (monus j i) (pairT d L)) zero) as [ri,ro]
      with [hp,ht,hx,hy,hj,hi,left,right,li]
    · refine cleared_table_congr (select_one _ _ _ (eqb_of_eq ri)) (.eqRefl _) ?_
      have e := (word_degree_split _ _ _ _ hj hi li ri).andE₁
      ipra_rw [e,pw_add] using [subst_clearedTable,pw]
      exact cleared_tensor_mul hp ht (cleared_words_at hx left) (cleared_words_at hy right)
    · have nil := jet_support_at _ _ _ _ _ _ _ hy.andE₁ right ro
      refine cleared_table_congr (select_zero _ _ _ (eqb_of_ne ro))
        ((mul_pair_congr _ _ _ _ (.eqRefl _) nil).eqTrans (empty_product _ _ _ _ _)) ?_
      rw [coordinate_zero]
      exact cleared_zero _ _ _ _ _ hp
  · have nil := jet_support_at _ _ _ _ _ _ _ hx.andE₁ left lo
    refine cleared_table_congr (select_zero _ _ _ (eqb_of_ne lo))
      ((mul_pair_congr _ _ _ _ nil (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)) ?_
    rw [coordinate_zero]
    exact cleared_zero _ _ _ _ _ hp

#print axioms cleared_words_at
#print axioms cleared_word_pair

end LeanProofs.IPRA.Algebra.FiniteSeries
