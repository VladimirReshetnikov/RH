import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesPrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangular
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalSelectors

/-! # Appending the last diagonal copy of a matrix -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_zero_word)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d k i j l N : PTm n}

theorem high_offset (hn : Γ ⊢[PRAAx] N ≐ l+d) (hi : Γ ⊢[PRAAx] lt i N)
    (late : Γ ⊢[PRAAx] le l i) : Γ ⊢[PRAAx] lt (monus i l) d := by
  ipra_le! with [eq_add_of_le late,hn,hi]

theorem copies_last_top (B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i (d*k)) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p (d*succ k) (copies p d (succ k) B) i (d*k+j) ≐ zero := by
  have a := Common.pos_of_one_le hd
  have b := block_index hd hi
  have ne : Γ ⊢[PRAAx] neg (quo i d ≐ k) :=
    .impI (lt_irrefl _ _ (lt_congr .hyp0 (.eqRefl _) b.wk))
  ipra_rw [pair_eta a i,IPRA.mul_comm d k] using [subst_entry]
  exact copies_other _ hp hd (lt_of_lt_of_le b (le_succ_self _)) (le_refl _) ne (div_mod_at a).andE₂ hj

theorem copies_last_bottom (k B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p (d*succ k) (copies p d (succ k) B) (d*k+i) (d*k+j) ≐ entry p d B i j := by
  ipra_rw [IPRA.mul_comm d k] using [subst_entry]
  exact copies_same _ hp hd (le_refl _) hi hj

theorem copies_last_column (k B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i (d*succ k)) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p (d*succ k) (copies p d (succ k) B) i (d*k+j) ≐
      entry p (d*succ k) (vertical p (d*k) d d zero B) i j := by
  have hn := mul_succ (Γ := Γ) d k
  ipra_cases (lt_or_le i (d*k)) as [low,high] with [hp,hd,hi,hj,hn]
  · exact (copies_last_top _ hp hd low hj).eqTrans
      ((vertical_top _ _ hp hn low hj).eqTrans (coef_zero_word hp _)).eqSymm
  have a := high_offset hn hi high
  ipra_rw [eq_add_of_le high] using [subst_entry]
  refine Prf.eqTrans ?_ (vertical_bottom _ _ hp hn a hj).eqSymm
  exact copies_last_bottom _ _ hp hd a hj

theorem copies_first_columns (B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i (d*succ k)) (hj : Γ ⊢[PRAAx] lt j (d*k)) :
    Γ ⊢[PRAAx] entry p (d*succ k) (copies p d (succ k) B) i j ≐
      entry p (d*succ k) (vertical p (d*k) d (d*k) (copies p d k B) zero) i j := by
  have hn := mul_succ (Γ := Γ) d k
  ipra_cases (lt_or_le i (d*k)) as [low,high] with [hp,hd,hi,hj,hn]
  · exact (copies_prefix_entry _ hp hd (le_succ_self _) low hj).eqTrans (vertical_top _ _ hp hn low hj).eqSymm
  refine (copies_high _ hp hd (le_succ_self _) hi hj high).eqTrans ?_
  have a := high_offset hn hi high
  ipra_rw [eq_add_of_le high] using [subst_entry]
  exact ((vertical_bottom _ _ hp hn a hj).eqTrans (coef_zero_word hp _)).eqSymm

theorem copies_append_entry (k B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i (d*succ k)) (hj : Γ ⊢[PRAAx] lt j (d*succ k)) :
    Γ ⊢[PRAAx] entry p (d*succ k) (copies p d (succ k) B) i j ≐
      entry p (d*succ k) (triangular p (d*succ k) (d*k) d (copies p d k B) zero B) i j := by
  have hn := mul_succ (Γ := Γ) d k
  ipra_cases (lt_or_le j (d*k)) as [low,high] with [hp,hd,hn,hj,hi]
  · exact (copies_first_columns _ hp hd hi low).eqTrans (horizontal_left _ _ hp hi low).eqSymm
  have a := high_offset hn hj high
  ipra_rw [eq_add_of_le high] using [subst_entry]
  exact (copies_last_column _ _ hp hd hi a).eqTrans
    (horizontal_right _ _ hp (vertical_lt _ _ _ hp hn) hi).eqSymm

theorem copies_append (k B : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] copies p d (succ k) B ≐
      triangular p (d*succ k) (d*k) d (copies p d k B) zero B := by
  have hn := mul_succ (Γ := Γ) d k
  refine ext hp (copies_lt _ _ _ hp) ?_ ?_
  · exact horizontal_lt hn (vertical_lt _ _ _ hp hn) (vertical_lt _ _ _ hp hn)
  unfold agree sameColumn triangular
  ipra_enter [hj,hi] with [hp,hd,hn] using [subst_entry,subst_copies,subst_horizontal,subst_vertical]
  exact copies_append_entry _ _ hp hd hi hj

#print axioms copies_append

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
