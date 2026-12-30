import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryColumns
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryProduct

/-! # Columns surviving a binary average

A negative real coefficient needs some row which flips its sign.
A program I gives the index of that row. No witness is required
for a coefficient whose real part is already nonnegative. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianPositiveRealArithmetic (sign sign_congr subst_sign)
open GaussianRationalFubini (rowSumBody column)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalSyntheticDivision (qone subst_qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signs (S : PTm 3) (M j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ binary (inst3 S (var 0) (Syn.shift j) (Syn.shift x)))

def supported (S : PTm 3) (M i j x a : PTm n) :=
  (lt i M ⋏ inst3 S i j x ≐ qnegative qone) ⋎ sign (fstT a)

def valid (S : PTm 3) (c I : PTm 2) (M N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    signs S (Syn.shift M) (var 0) (Syn.shift x) ⋏
    supported S (Syn.shift M) (inst2 I (var 0) (Syn.shift x)) (var 0) (Syn.shift x)
      (inst2 c (var 0) (Syn.shift x)))

ipra_subst signs [Syn.shift_subst,Syn.subst_shift,subst_inst3,subst_binary]
ipra_subst supported [subst_sign,subst_inst3,subst_qone,subst_qnegative]
ipra_subst valid [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem column_nonnegative (S : PTm 3) (c : PTm 2) (M i j x : PTm n)
    (hs : Γ ⊢[PRAAx] signs S M j x)
    (hc : Γ ⊢[PRAAx] supported S M i j x (inst2 c j x)) :
    Γ ⊢[PRAAx] sign (fstT (column (table S c) j (pw two M) (pairT M x))) := by
  refine sign_congr (congrFst (column_total S c M j x)).eqSymm ?_
  refine row_sign (rowSumBody (factor S)) i M (pairT two (pairT j x)) _ ?_ ?_
  · ipra_enter [hi] using [subst_pairT]
    simpa only [pairSum,GaussianRationalFubini.row_sum_body_at] using! pair_binary S (var 0) (Syn.shift j) (Syn.shift x) (hs.allOpen.wk.impE hi)
  · unfold supported at hc
    ipra_cases hc as [off,pos]
    · exact .orI₁ (.andI off.andE₁ (pair_cancel S i j x off.andE₂))
    · exact .orI₂ pos

#print axioms column_nonnegative

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
