import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBases

/-! # Extending the first i columns of a matrix to a basis

Only the i initial columns need be independent. The extension is
the first retained suffix of the packed prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_before)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A i j u : PTm n}

def initial (p N A i : PTm n) := rem (code p N A) (pw (pw p N) i)

def complete (p N A i : PTm n) := basisAt p N i (initial p N A i) zero

ipra_subst initial [subst_code]
ipra_subst complete [subst_basisAt,subst_initial]

theorem initial_lt (N A i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (initial p N A i) (pw (pw p N) i) :=
  (div_mod_at (Common.pos_of_one_le (pw_one_le (pw_one_le (le_trans Common.one_le_two hp) _) _))).andE₂

private theorem code_append (N A i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] code p N A ≐
      append (pw p N) i (initial p N A i) (quo (code p N A) (pw (pw p N) i)) := by
  have pos := pw_one_le (pw_one_le (le_trans Common.one_le_two hp) N) i
  exact (div_mod_at (x := code p N A) (Common.pos_of_one_le pos)).andE₁.eqTrans
    (by unfold append initial; ipra_ring)

private theorem matrix_congr (p N : PTm n) {x y : PTm n} (a : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] matrix p N x ≐ matrix p N y := by
  ipra_rw [a] using [subst_matrix]

private theorem split (i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt A (volume p N one)) :
    Γ ⊢[PRAAx] A ≐ matrix p N (append (pw p N) i (initial p N A i) (quo (code p N A) (pw (pw p N) i))) := by
  exact (matrix_code hp hn ha).eqSymm.eqTrans (matrix_congr p N (code_append N A i hp))

theorem initial_independent (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] le i N) (ha : Γ ⊢[PRAAx] lt A (volume p N one))
    (h : Γ ⊢[PRAAx] independent p N A zero i) :
    Γ ⊢[PRAAx] independent p N (matrix p N (initial p N A i)) zero i := by
  ipra_rw [split i hp hn ha] at h using [subst_independent]
  unfold independent
  ipra_enter [hu,z] with [h,hp,hi] using
    [subst_initial,subst_code,subst_independent,subst_vanishes,subst_matrix,subst_append]
  refine independent_at h hu (all_rows _ _ _ _ _ ?_)
  ipra_enter [ha] with [hp,hi,hu,z] using [subst_rowValue,subst_matrix,subst_append,
    subst_initial,subst_code,subst_vanishes]
  exact (congrAp2 remF (old_row _ _ hp hi hu ha) (.eqRefl _)).eqTrans (read_row _ _ _ _ _ _ z ha)

theorem complete_independent (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] le i N) (ha : Γ ⊢[PRAAx] lt A (volume p N one))
    (h : Γ ⊢[PRAAx] independent p N A zero i) :
    Γ ⊢[PRAAx] independent p N (complete p N A i) zero N :=
  (basisAt_spec hp hi (initial_lt _ _ _ hp.andE₁) (initial_independent hp.andE₁ hn hi ha h)
    (completion_positive hp.andE₁ hi)).andE₂

theorem complete_column (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le i N) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] column p N (complete p N A i) zero j ≐ column p N A zero j := by
  have hn := lt_of_lt_of_le hj hi
  refine (basisAt_column _ _ hp hi hj).eqTrans ((matrix_at _ hp hn).eqTrans
    (Prf.eqTrans ?_ (code_at _ hp hn)))
  exact ((coef_congr (.eqRefl _) (code_append N A i hp) (.eqRefl _)).eqTrans
    (digit_before _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp) N) hj)).eqSymm

private theorem act_congr (p N u : PTm n) {x y : PTm n} (a : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] act p N x zero u ≐ act p N y zero u := by
  ipra_rw [a] using [subst_act]

theorem complete_action (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] le i N) (ha : Γ ⊢[PRAAx] lt A (volume p N one))
    (hu : Γ ⊢[PRAAx] lt u (pw p i)) :
    Γ ⊢[PRAAx] act p N (complete p N A i) zero u ≐ act p N A zero u := by
  refine (basisAt_action _ _ hp hi hu).eqTrans (Prf.eqSymm ?_)
  exact (act_congr _ _ _ (split i hp hn ha)).eqTrans (old_action _ _ hp hi hu)

#print axioms complete_independent
#print axioms complete_column
#print axioms complete_action

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
