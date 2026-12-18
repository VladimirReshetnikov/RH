import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompletions
import IPRADerivations.Foundations.PrefixSelection

/-! # Choosing a basis extending an independent packed prefix -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_before)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.PrefixSum (extensions suffix subst_suffix suffix_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i t r j u : PTm n}

def suffixAt (p N i t r : PTm n) :=
  suffix keep t (pw (pw p N) i) (pw (pw p N) (monus N i)) (data p N N) r

def basisAt (p N i t r : PTm n) :=
  matrix p N (append (pw p N) i t (suffixAt p N i t r))

ipra_subst suffixAt [subst_suffix,subst_data]
ipra_subst basisAt [subst_matrix,subst_append,subst_suffixAt]

theorem completions_of_independent (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] le i N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i))
    (h : Γ ⊢[PRAAx] independent p N (matrix p N t) zero i) :
    Γ ⊢[PRAAx] extensions (sgB keep) t (pw (pw p N) i) (pw (pw p N) (monus N i)) (data p N N) ≐
      completionProduct p N i := by
  refine (completion_count hp hi ht).eqTrans ((congrMul (.eqRefl _) ?_).eqTrans (Common.mul_one_right _))
  rw [inst2_sgB]
  exact sg_of_ne (nz_of_one (kept h))

theorem basisAt_spec (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] le i N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) (h : Γ ⊢[PRAAx] independent p N (matrix p N t) zero i)
    (hr : Γ ⊢[PRAAx] lt r (completionProduct p N i)) :
    Γ ⊢[PRAAx] lt (suffixAt p N i t r) (pw (pw p N) (monus N i)) ⋏
      independent p N (basisAt p N i t r) zero N := by
  have s := suffix_spec keep (lt_congr (.eqRefl _) (completions_of_independent hp hi ht h).eqSymm hr)
  exact .andI s.andE₁ (of_kept s.andE₂)

theorem basisAt_column (t r : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] column p N (basisAt p N i t r) zero j ≐ column p N (matrix p N t) zero j := by
  have hjn := lt_of_lt_of_le hj hi
  exact (matrix_at _ hp hjn).eqTrans ((digit_before _ _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp) N) hj).eqTrans (matrix_at _ hp hjn).eqSymm)

theorem basisAt_action (t r : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (hu : Γ ⊢[PRAAx] lt u (pw p i)) :
    Γ ⊢[PRAAx] act p N (basisAt p N i t r) zero u ≐ act p N (matrix p N t) zero u :=
  old_action _ _ hp hi hu

#print axioms basisAt_spec
#print axioms basisAt_column
#print axioms basisAt_action

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
