import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnExtension
import IPRADerivations.Foundations.RuntimeWordAppend

/-! # Packing a matrix by columns

The j-th digit in radix p^N is the whole j-th column. This gives
a bijection with the single-matrix tuple codes. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadKrylov (word subst_word read_word below args subst_args)
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A i t v : PTm n}

def readColumn : PTm 2 :=
  let z := fstT (var 1)
  digit (pw (fstT z) (sndT z)) (fstT (sndT (var 1))) (var 0)

def matrix (p N t : PTm n) := build readColumn p N one t

def storeColumn : PTm 2 :=
  let z := fstT (var 1)
  column (fstT z) (sndT z) (fstT (sndT (var 1))) zero (var 0)

def code (p N A : PTm n) := word storeColumn (pw p N) N (args p N A zero)

ipra_subst matrix [subst_build]
ipra_subst code [subst_args,subst_word]

theorem read_at (p N t i : PTm n) :
    Γ ⊢[PRAAx] inst2 readColumn i (args p N t zero) ≐ digit (pw p N) t i := by
  unfold args
  ipra_eval [readColumn,subst_digit]

theorem store_at (p N A i : PTm n) :
    Γ ⊢[PRAAx] inst2 storeColumn i (args p N A zero) ≐ column p N A zero i := by
  unfold args
  ipra_eval [storeColumn,subst_column]

theorem matrix_lt (t : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (matrix p N t) (volume p N one) :=
  build_lt _ _ _ _ _ hp hn

theorem code_lt (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (code p N A) (pw (pw p N) N) :=
  below _ _ _ _ (le_trans hp (le_base_pw hn))

theorem matrix_at (t : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] column p N (matrix p N t) zero i ≐ digit (pw p N) t i := by
  have e := read_at (Γ := Γ) p N t i
  have h := pw_one_le (le_trans Common.one_le_two hp) N
  exact (build_column _ _ _ _ _ _ _ hp (le_refl one) hi (lt_congr e.eqSymm (.eqRefl _)
    (div_mod_at (Common.pos_of_one_le h)).andE₂)).eqTrans e

theorem code_at (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit (pw p N) (code p N A) i ≐ column p N A zero i := by
  have b := le_trans hp (le_base_pw (le_trans (Common.one_le_succ _) hi))
  exact (read_word _ _ _ _ _ b hi).eqTrans ((congrAp2 remF (store_at _ _ _ _) (.eqRefl _)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_two_le b) (column_lt _ _ _ _ _ hp)).andE₂)

theorem code_matrix (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) N)) :
    Γ ⊢[PRAAx] code p N (matrix p N t) ≐ t := by
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift (pw p N)) (Syn.shift (code p N (matrix p N t))) (var 0) ≐
        digit (Syn.shift (pw p N)) (Syn.shift t) (var 0)) := by
    ipra_enter [hi] with [hp] using [subst_code,subst_matrix,subst_digit]
    exact (code_at _ hp hi).eqTrans (matrix_at _ hp hi)
  exact word_ext (pw_one_le (le_trans Common.one_le_two hp) N) (code_lt _ hp hn) ht
    (h.allOpen.wk.impE .hyp0)

theorem matrix_code (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hA : Γ ⊢[PRAAx] lt A (volume p N one)) :
    Γ ⊢[PRAAx] matrix p N (code p N A) ≐ A := by
  have h : Γ ⊢[PRAAx] columnsAgree p N (matrix p N (code p N A)) A zero := by
    unfold columnsAgree
    ipra_enter [hi] with [hp] using [subst_matrix,subst_code,subst_column]
    exact (matrix_at _ hp hi).eqTrans (code_at _ hp hi)
  refine columns_ext _ _ _ _ _ hp hn (matrix_lt _ hp hn) hA ?_
  ipra_enter [hl] with [h] using [subst_columnsAgree,subst_matrix,subst_code]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hl) (zero_le _)] using [subst_columnsAgree]
  exact h

theorem last_column (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) (hv : Γ ⊢[PRAAx] lt v (pw p N)) :
    Γ ⊢[PRAAx] column p N (matrix p N (append (pw p N) i t v)) zero i ≐ v :=
  (matrix_at _ hp hi).eqTrans (Foundations.RuntimeWordAppend.digit_new _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp) N) ht hv)

#print axioms code_matrix
#print axioms matrix_code
#print axioms last_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
