import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnDependentColumn
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnStableDecomposition
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovColumns

/-! # Invariance of the maximal independent Krylov prefix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle
open GRH.SpreadSingular (unitVector)
open GRH (coef_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A C k i j : PTm n}

/-- The original operator in the basis extending its first independent Krylov columns. -/
def adapted (p N A k : PTm n) :=
  let C := cyclicColumns p N A
  conjugate p N (completionInverse p N C k) (completion p N C k) A

ipra_subst adapted [subst_conjugate,subst_completionInverse,subst_completion,subst_cyclicColumns]

theorem completion_first (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] fixesFirst p N C)
    (a : Γ ⊢[PRAAx] maximalPrefix p N C k) :
    Γ ⊢[PRAAx] fixesFirst p N (completion p N C k) := by
  have u := le_trans Common.one_le_two hf.andE₁
  have c := completion_column hf.andE₁ a (maximalPrefix_pos hf h a)
  unfold fixesFirst
  ipra_enter [hi] with [u,c,h] using [subst_entry,subst_column,subst_completion,subst_fixesFirst]
  refine (entry_digit _ _ u hi).eqTrans ((coef_congr (.eqRefl _) c (.eqRefl _)).eqTrans ?_)
  exact (entry_digit _ _ u hi).eqSymm.eqTrans (fixesFirst_at h hi)

theorem adapted_column (hf : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (a : Γ ⊢[PRAAx] maximalPrefix p N (cyclicColumns p N A) k)
    (hj : Γ ⊢[PRAAx] lt j k) (h : Γ ⊢[PRAAx] lt (succ j) N) :
    let C := cyclicColumns p N A
    Γ ⊢[PRAAx] column p N (adapted p N A k) j ≐
      mul p N N one (completionInverse p N C k) (column p N C (succ j)) := by
  have u := le_trans Common.one_le_two hf.andE₁
  refine (column_mul _ _ _ _ u (le_of_lt h)).eqTrans ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans ?_)
  exact mul_eq _ _ _ _ (.eqRefl _) ((mul_eq _ _ _ _ (.eqRefl _) (completion_column hf.andE₁ a hj)).eqTrans
    (cyclicColumns_step u ha h).eqSymm)

theorem adapted_shift (hf : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (a : Γ ⊢[PRAAx] maximalPrefix p N (cyclicColumns p N A) k)
    (hj : Γ ⊢[PRAAx] lt (succ j) k) :
    Γ ⊢[PRAAx] column p N (adapted p N A k) j ≐ unitVector p N (succ j) :=
  (adapted_column hf ha a (le_of_lt hj) (lt_of_lt_of_le hj a.andE₁)).eqTrans (completionInverse_column hf a hj)

theorem adapted_short (hf : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (a : Γ ⊢[PRAAx] maximalPrefix p N (cyclicColumns p N A) k)
    (hk : Γ ⊢[PRAAx] lt k N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt (column p N (adapted p N A k) j) (pw p k) := by
  ipra_cases (lt_or_eq_of_le hj) as [before,last] with [hf,ha,a,hk,hj]
  · have u := le_trans Common.one_le_two hf.andE₁
    exact lt_congr (adapted_shift hf ha a before).eqSymm (.eqRefl _)
      (lt_of_lt_of_le (unit_short hf.andE₁ (lt_of_lt_of_le before a.andE₁)) (pw_le_pw_exp u before))
  have e := adapted_column hf ha a hj (lt_of_le_of_lt hj hk)
  ipra_rw [last] at e using [subst_column,subst_mul]
  exact lt_congr e.eqSymm (.eqRefl _) (completionInverse_next hf a hk)

theorem adapted_stable (hf : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (a : Γ ⊢[PRAAx] maximalPrefix p N (cyclicColumns p N A) k)
    (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] stable p N (matrix p N (adapted p N A k)) k := by
  unfold stable
  ipra_enter [hj] with [hf,ha,a,hk] using [subst_field,subst_size,subst_maximalPrefix,subst_cyclicColumns,
    subst_matrix,GRH.SpreadSingular.subst_column,subst_adapted]
  exact lt_congr (matrix_at _ hf.andE₁ (lt_of_lt_of_le hj a.andE₁)).eqSymm (.eqRefl _)
    (adapted_short hf ha a hk hj)

#print axioms completion_first
#print axioms adapted_shift
#print axioms adapted_stable

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
