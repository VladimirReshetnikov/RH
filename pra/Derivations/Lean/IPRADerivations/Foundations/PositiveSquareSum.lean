import IPRADerivations.Foundations.ExactSquare
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusInversion
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! # Reindex a weighted sum over positive squares by their roots -/

namespace LeanProofs.IPRA.Foundations.PositiveSquareSum

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (shift_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eqb_comm')
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (one_inst)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion (shift_inst2)
open LeanProofs.IPRA.Signum (sg sg_succ sg_zero)
open ExactSquare (square_index_eqb isqrt_square)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n

/-- Retain only the positive square arguments of the natural body `w`. -/
def positiveSquareBody (w : PTm 2) : PTm 2 :=
  (sg (var 0) * eqb (var 0) (square (isqrt (var 0)))) * w

private def squareGrid (w : PTm 2) : PTm 3 :=
  eqb (var 0) (square (succ (var 1))) * Syn.subst ![var 0, var 2] w

/-- Read `w` at the square of the successor of its index. -/
def squareValues (w : PTm 2) : PTm 2 :=
  Syn.subst ![square (succ (var 0)), var 1] w

private theorem inst_square_grid (w : PTm 2) (d j x : PTm k) :
    inst3 (squareGrid w) d j x = eqb d (square (succ j)) * inst2 w d x := by
  simp only [inst3, squareGrid, square, PTm.subst_mul, subst_eqb,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, subst_reindex2]

theorem inst_square_values (w : PTm 2) (j x : PTm k) :
    inst2 (squareValues w) j x = inst2 w (square (succ j)) x := by
  simp only [inst2, squareValues, square, subst_reindex2, ConciseIPRA.PTm.subst_succ,
    PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem inst_positive_square (w : PTm 2) (d x : PTm k) :
    inst2 (positiveSquareBody w) d x = (sg d * eqb d (square (isqrt d))) * inst2 w d x := by
  simp [inst2, positiveSquareBody, square, isqrt]

private theorem square_grid_row_at (w : PTm 2) (d j x : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (squareGrid w)) j (pairT d x) ≐
      eqb d (square (succ j)) * inst2 w d x := by
  rw [inst2_rowB, inst_square_grid]
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _))
    (congrInst2 w (fst_pair _ _) (snd_pair _ _))

private theorem square_grid_col (w : PTm 2) {n j : PTm k} (x : PTm k) (h : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] inst2 (pB (squareGrid w)) j (pairT (succ (square n)) x) ≐
      inst2 (squareValues w) j x := by
  rw [inst_square_values]
  have h' := Order.lt_succ_of_le (sq_le_sq h)
  refine (pB_at _ _ _ _).eqTrans ((sum_congr_bounded (colB (squareGrid w)) (dB w) _
    (pairT (square (succ j)) x) _ (.allI (.impI ?_))).eqTrans (sum_delta w h'))
  simp only [inst2_colB, inst_square_grid, inst2_dB, shift_pairT, square, shift_mul',
    shift_succ'']
  exact congrMul ((Common.congrEqb (.eqRefl _) (congrMul (congrSucc (fst_pair _ _))
    (congrSucc (fst_pair _ _)))).eqTrans ((eqb_comm' _ _).eqTrans
    (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _))))
    (congrInst2 w (.eqRefl _) ((snd_pair _ _).eqTrans (snd_pair _ _).eqSymm))

private theorem square_grid_row_zero (w : PTm 2) (d n x : PTm k)
    (h : Γ.map Fm.shift ⊢[PRAAx] neg (Syn.shift d ≐ square (succ (var 0)))) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (squareGrid w))) n (pairT d x) ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT]
  exact (square_grid_row_at w _ _ _).eqTrans (mul_eq_zero_of_left (eqb_of_ne h.wk))

private theorem square_grid_row_single (w : PTm 2) {d n r : PTm k} (x : PTm k)
    (hd : Γ ⊢[PRAAx] d ≐ square (succ r)) (hr : Γ ⊢[PRAAx] lt r n) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (squareGrid w))) n (pairT d x) ≐ inst2 w d x := by
  have hd' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift d ≐ square (succ (Syn.shift r)) := by
    simpa only [square, shift_mul', shift_succ''] using Order.shift_eq hd
  have hs := sum_scale_bounded (rowB (squareGrid w)) (dB (one : PTm 2)) n
    (inst2 w d x) (pairT r zero) (pairT d x) (.allI (.impI (by
      simp only [shift_pairT, shift_inst2, inst2_dB, one_inst]
      refine (square_grid_row_at w _ _ _).eqTrans ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) ?_))
      exact (square_index_eqb hd'.wk).eqTrans ((Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _)).eqTrans
        (Common.mul_one_right' _)))))
  have hdelta := sum_delta (one : PTm 2) (x := zero) hr
  rw [one_inst] at hdelta
  exact hs.eqTrans ((congrMul (.eqRefl _) hdelta).eqTrans (Common.mul_one_right _))

private theorem square_grid_row (w : PTm 2) {d n : PTm k} (x : PTm k)
    (h : Γ ⊢[PRAAx] le d (square n)) :
    Γ ⊢[PRAAx] inst2 (positiveSquareBody w) d x ≐
      inst2 (oB (squareGrid w)) d (pairT n x) := by
  rw [inst_positive_square]
  refine .eqTrans ?_ (oB_at _ _ _ _).eqSymm
  ipra_rcases zero_or_succ d as hd | hdPos with [h]
  · have hd' : ((d ≐ zero) :: Γ).map Fm.shift ⊢[PRAAx] Syn.shift d ≐ zero := by
      simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using Order.shift_eq hd
    have lhs0 : ((d ≐ zero) :: Γ) ⊢[PRAAx]
        (sg d * eqb d (square (isqrt d))) * inst2 w d x ≐ zero := by
      ipra_rw [congrSg hd, sg_zero, zero_mul, zero_mul]
    refine lhs0.eqTrans (square_grid_row_zero w d n x (.impI ?_)).eqSymm
    exact succ_ne_zero (Common.eq_of_sq_eq
      ((Prf.hyp0.eqSymm.eqTrans hd'.wk).eqTrans (zero_mul zero).eqSymm))
  · have hs := (congrSg hdPos).eqTrans (sg_succ _)
    ipra_rcases eq_or_ne d (square (isqrt d)) as hdSq | hn with [h, hdPos, hs]
    · let Δ := (d ≐ square (isqrt d)) :: (d ≐ succ (pred d)) :: Γ
      have hr : Δ ⊢[PRAAx] isqrt d ≐ succ (pred (isqrt d)) :=
        Common.pos_of_one_le (Isqrt.le_of_sq_le (by ipra_le! with [hdPos]))
      have hrN' : Δ ⊢[PRAAx] lt (pred (isqrt d)) n := by
        have hrN := Common.le_of_sq_le (le_congr hdSq (.eqRefl _) h)
        ipra_le! with [hr, hrN]
      have rhs := square_grid_row_single w x (hdSq.eqTrans (congrMul hr hr)) hrN'
      ipra_rw [hs, eqb_of_eq hdSq, one_mul, one_mul, rhs]
    · let Δ := neg (d ≐ square (isqrt d)) :: (d ≐ succ (pred d)) :: Γ
      have hn' : Δ.map Fm.shift ⊢[PRAAx] neg (Syn.shift d ≐ square (isqrt (Syn.shift d))) := by
        simpa [Δ, Fm.shift, Syn.shift, square, isqrt] using hn.shift
      have lhs0 : Δ ⊢[PRAAx] (sg d * eqb d (square (isqrt d))) * inst2 w d x ≐ zero := by
        ipra_rw [eqb_of_ne hn, mul_zero, zero_mul]
      refine lhs0.eqTrans (square_grid_row_zero w d n x (.impI ?_)).eqSymm
      have he : ((Syn.shift d ≐ square (succ (var 0))) :: Δ.map Fm.shift) ⊢[PRAAx]
          isqrt (Syn.shift d) ≐ succ (var 0) :=
        (congrAp1 isqrtF Prf.hyp0).eqTrans (isqrt_square _)
      exact .impE hn'.wk (Prf.hyp0.eqTrans (congrMul he.eqSymm he.eqSymm))

/-- Reindex a weighted sum over positive squares at most `N²` by the roots `1,…,N`. -/
theorem positive_square_sum (w : PTm 2) (N x : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (positiveSquareBody w)) (succ (square N)) x ≐
      ap2 (sumF (squareValues w)) N x := by
  let a := squareGrid w
  let M := succ (square N)
  have hshift : Syn.shift M = succ (square (Syn.shift N)) := by simp [M, square, Syn.shift]
  refine (sum_congr_bounded (positiveSquareBody w) (oB a) x (pairT N x) M
    (.allI (.impI ?_))).eqTrans ((fubini a M N x).eqTrans
      (sum_congr_bounded (pB a) (squareValues w) (pairT M x) x N (.allI (.impI ?_))))
  · simp only [shift_pairT, hshift]
    exact square_grid_row w _ (Order.le_of_lt_succ Prf.hyp0)
  · simp only [shift_pairT, hshift]
    exact square_grid_col w _ Prf.hyp0


#print axioms positive_square_sum

end LeanProofs.IPRA.Foundations.PositiveSquareSum
