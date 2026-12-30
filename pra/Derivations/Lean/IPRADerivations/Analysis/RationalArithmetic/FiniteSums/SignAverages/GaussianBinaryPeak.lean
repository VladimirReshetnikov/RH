import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryColumnOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianRealMean

/-! # Computing a large value on a binary cube

Add a distinguished constant one to the sum of the signed terms.
Summing over the words first shows that the real mean is at least
one. Select a word attaining the largest real part. The index of
this word only uses the sign matrix and coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianRationalFiniteSum (addBody inst2_addBody sum)
open GaussianRationalFubini (row rowSumBody row_sum_at rowFirst columnSumBody columnFirst
  column_sum_at fubini)
open GaussianRationalHorner (qadd)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr)
open GaussianRealMaximum (realNonnegative mean_one winner winner_lt winner_one)
open GaussianPositiveRealArithmetic (sign_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (S : PTm 3) (c : PTm 2) := GaussianRationalFiniteSum.addBody (rowSumBody (table S c)) qone

def value (S : PTm 3) (c : PTm 2) (M N x w : PTm n) :=
  qadd (row (table S c) w N (pairT M x)) qone

def word (S : PTm 3) (c : PTm 2) (M N x : PTm n) :=
  winner (body S c) (pw two M) (pairT N (pairT M x))

ipra_subst word
ipra_subst value

theorem body_at (S : PTm 3) (c : PTm 2) (M N x w : PTm n) :
    Γ ⊢[PRAAx] inst2 (body S c) w (pairT N (pairT M x)) ≐ value S c M N x w := by
  unfold body
  rw [GaussianRationalFiniteSum.inst2_addBody]
  refine qadd_congr (row_sum_at _ _ _ _) ?_
  simp only [inst2,subst_qone]
  exact .eqRefl _

theorem mean (S : PTm 3) (c I : PTm 2) (M N x : PTm n)
    (h : Γ ⊢[PRAAx] valid S c I M N x) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint (pw two M)))
      (fstT (sum (body S c) (pw two M) (pairT N (pairT M x)))) := by
  refine mean_one _ _ _ _ _ _ (GaussianRationalFubini.fubini (table S c) (pw two M) N (pairT M x)) ?_
  unfold realNonnegative
  ipra_enter [hj] using [subst_pairT]
  ipra_scope j sh Δ shifting [M,x]
  have both := h.allOpen.wk.impE hj
  have pos := column_nonnegative S c M' (inst2 I j x') j x' both.andE₁ both.andE₂
  have read := column_sum_at (Γ := Δ) (table S c) j (pw two M') (pairT M' x')
  simpa only [GaussianRationalFubini.column_sum_body_at] using! sign_congr (congrFst read).eqSymm pos

theorem word_lt (S : PTm 3) (c : PTm 2) (M N x : PTm n) :
    Γ ⊢[PRAAx] lt (word S c M N x) (pw two M) :=
  winner_lt _ _ _ (power_positive two M Common.one_le_two)

theorem peak (S : PTm 3) (c I : PTm 2) (M N x : PTm n)
    (h : Γ ⊢[PRAAx] valid S c I M N x) :
    Γ ⊢[PRAAx] rationalLE (fstT qone) (fstT (value S c M N x (word S c M N x))) :=
  rationalLE_congr (.eqRefl _) (congrFst (body_at _ _ _ _ _ _))
    (winner_one _ _ _ (power_positive two M Common.one_le_two) (mean S c I M N x h))

#print axioms body_at
#print axioms mean
#print axioms word_lt
#print axioms peak

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
