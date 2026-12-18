import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnInitial
import IPRADerivations.Foundations.WordZip
import IPRADerivations.Foundations.BlockDigit

/-! # Matrices with fixed left block and freely varying right blocks

The high word of each remaining column gives the corresponding
column of the lower-right block T. The low words form the rectangular
upper-right block X. The left i columns are copied from S. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append append_quotient digit_before subst_append)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_quotient subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i j : PTm n}

def rightWord (p N i T X : PTm n) :=
  Foundations.WordZip.join (pw p (monus N i)) (pw p i) (monus N i) T X

def blockCode (p N i S T X : PTm n) :=
  append (pw p N) i (initial p N S i) (rightWord p N i T X)

def blockMatrix (p N i S T X : PTm n) := matrix p N (blockCode p N i S T X)

ipra_subst rightWord [Foundations.WordZip.subst_join]
ipra_subst blockCode [subst_append,subst_initial,subst_rightWord]
ipra_subst blockMatrix [subst_matrix,subst_blockCode]

theorem block_radix (p : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] pw p N ≐ pw p (monus N i) * pw p i :=
  (congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans
    ((pw_add _ _ _).eqTrans (mul_comm _ _))

theorem rightWord_lt (T X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] lt (rightWord p N i T X) (pw (pw p N) (monus N i)) := by
  have h := le_trans Common.one_le_two hp
  exact lt_congr (.eqRefl _) (congrAp2 powF (.eqRefl _) (block_radix p hi).eqSymm)
    (Foundations.WordZip.join_lt _ _ _ (pw_one_le h _) (pw_one_le h _))

theorem blockCode_lt (S T X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] lt (blockCode p N i S T X) (pw (pw p N) N) :=
  lt_congr (.eqRefl _)
    ((congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans (pw_add _ _ _)).eqSymm
    (Foundations.MixedRadixExpansion.append_interval (initial_lt _ _ _ hp) (rightWord_lt _ _ hp hi))

theorem block_left (S T X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] column p N (blockMatrix p N i S T X) zero j ≐ column p N S zero j :=
  (matrix_at _ hp (lt_of_lt_of_le hj hi)).eqTrans ((digit_before _ _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp) _) hj).eqTrans (initial_digit _ hp hi hj))

theorem block_right (S T X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (hj : Γ ⊢[PRAAx] lt j (monus N i)) :
    Γ ⊢[PRAAx] column p N (blockMatrix p N i S T X) zero (i+j) ≐
      digit (pw p (monus N i)) T j * pw p i + digit (pw p i) X j := by
  have h := le_trans Common.one_le_two hp
  have m := pw_one_le h N
  have hj' : Γ ⊢[PRAAx] lt (i+j) N :=
    le_congr (add_succ _ _) (eq_add_of_le hi).eqSymm (add_le_add_left i hj)
  refine (matrix_at _ hp hj').eqTrans ((digit_quotient _ _ _ m).eqSymm.eqTrans ?_)
  have e := append_quotient _ _ _ (rightWord p N i T X) m (initial_lt N S i hp)
  exact (coef_congr (block_radix p hi) e (.eqRefl _)).eqTrans
    (Foundations.WordZip.join_digit T X (pw_one_le h _) (pw_one_le h _) hj)

#print axioms blockCode_lt
#print axioms block_left
#print axioms block_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
