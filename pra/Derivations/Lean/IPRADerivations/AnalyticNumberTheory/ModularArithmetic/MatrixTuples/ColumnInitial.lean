import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCoordinates
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSelectedSums

/-! # Reading the initial columns of a packed basis

Equality of initial codes is equivalent to agreeing column by column.
The truncated matrix acts like the original on every vector supported
in those columns. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B i j u b : PTm n}

theorem initial_action (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] le i N) (ha : Γ ⊢[PRAAx] lt A (volume p N one))
    (hu : Γ ⊢[PRAAx] lt u (pw p i)) :
    Γ ⊢[PRAAx] act p N (matrix p N (initial p N A i)) zero u ≐ act p N A zero u :=
  (basisAt_action _ zero hp hi hu).eqSymm.eqTrans (complete_action hp hn hi ha hu)

theorem initial_column (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le i N) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] column p N (matrix p N (initial p N A i)) zero j ≐ column p N A zero j :=
  (basisAt_column _ zero hp hi hj).eqSymm.eqTrans (complete_column _ hp hi hj)

theorem initial_digit (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le i N) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] digit (pw p N) (initial p N A i) j ≐ column p N A zero j :=
  (matrix_at _ hp (lt_of_lt_of_le hj hi)).eqSymm.eqTrans (initial_column _ hp hi hj)

theorem agree_at (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] initial p N A i ≐ initial p N B i) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] column p N A zero j ≐ column p N B zero j :=
  (initial_digit _ hp hi hj).eqSymm.eqTrans ((coef_congr (.eqRefl _) h (.eqRefl _)).eqTrans
    (initial_digit _ hp hi hj))

theorem initial_ext (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      column (Syn.shift p) (Syn.shift N) (Syn.shift A) zero (var 0) ≐
      column (Syn.shift p) (Syn.shift N) (Syn.shift B) zero (var 0))) :
    Γ ⊢[PRAAx] initial p N A i ≐ initial p N B i := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      digit (Syn.shift (pw p N)) (Syn.shift (initial p N A i)) (var 0) ≐
      digit (Syn.shift (pw p N)) (Syn.shift (initial p N B i)) (var 0)) := by
    ipra_enter [hj] with [hp,hi] using [subst_initial,subst_digit]
    exact (initial_digit _ hp hi hj).eqTrans ((h.allOpen.wk.impE hj).eqTrans
      (initial_digit _ hp hi hj).eqSymm)
  exact word_ext (pw_one_le (le_trans Common.one_le_two hp) N) (initial_lt _ _ _ hp)
    (initial_lt _ _ _ hp) (e.allOpen.wk.impE .hyp0)

theorem initial_full (hf : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt A (volume p N one))
    (hb : Γ ⊢[PRAAx] lt B (volume p N one))
    (h : Γ ⊢[PRAAx] initial p N A N ≐ initial p N B N) : Γ ⊢[PRAAx] A ≐ B := by
  refine columns_ext _ _ _ _ _ hf.andE₁ hf.andE₂.andE₁ ha hb ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hf,h] using [subst_field,subst_initial,subst_column]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hl) (zero_le _)] using [subst_column]
  exact agree_at hf.andE₁ (le_refl _) h hj

def basis (p N b : PTm n) := matrix p N (frame p N N b)

ipra_subst basis [subst_frame,subst_matrix]

theorem basis_belongs (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] lt b (survivors p N one)) :
    Γ ⊢[PRAAx] belongs p N one (basis p N b) := by
  have h := (frame_spec (lt_congr (.eqRefl _) (survivors_eq_count hf.andE₂.andE₂ hf.andE₂.andE₁) hb)).andE₂
  refine .andI (matrix_lt _ hf.andE₁ hf.andE₂.andE₁) (permute_all _ _ _ _ hf.andE₁ ?_)
  unfold regular
  ipra_enter [hl] with [h] using [subst_regularAt,subst_independent,subst_frame,subst_matrix,subst_basis]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hl) (zero_le _)] using [subst_regularAt]
  exact h

theorem basis_prefix (i : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] lt b (survivors p N one)) :
    Γ ⊢[PRAAx] basisPrefix p N i b ≐ initial p N (basis p N b) i := by
  have h := (frame_spec (lt_congr (.eqRefl _) (survivors_eq_count hf.andE₂.andE₂ hf.andE₂.andE₁) hb)).andE₁
  exact congrAp2 remF (code_matrix hf.andE₁ hf.andE₂.andE₁ h).eqSymm (.eqRefl _)

#print axioms initial_ext
#print axioms initial_full
#print axioms basis_belongs
#print axioms basis_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
