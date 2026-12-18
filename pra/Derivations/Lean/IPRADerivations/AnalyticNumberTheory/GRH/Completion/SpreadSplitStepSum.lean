import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitStep
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPairing

/-! Pass affine changes of vector words through a row and a
finite sum. The row takes its scalar on the left, and the
outer sum reduces only once after accumulation. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.PairedSum (mix_at sum_mix)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_step (T : PTm 2) (p m j w u v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (inst2 T (var 0) (Syn.shift w)) (Syn.shift p) ≐
        rem (inst2 T (var 0) (Syn.shift u) + Syn.shift j * inst2 T (var 0) (Syn.shift v))
          (Syn.shift p))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF T) m w) p ≐
      rem (ap2 (sumF T) m u + j * ap2 (sumF T) m v) p := by
  have e := (sum_mix (Γ := Γ) T (mB T) m u (pairT j v)).eqTrans
    (congrAdd (.eqRefl _) (sum_scale T m j v))
  refine Prf.eqTrans ?_ (congrAp2 remF e (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hi]
  ipra_rw [mix_at,mB_at] using [subst_inst2]
  exact h.allOpen.wk.impE hi

theorem row_step (p N a l u v j i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (rowValue p N a l (step p N u v j) i) p ≐
      rem (rowValue p N a l u i + j * rowValue p N a l v i) p :=
  (add_row _ _ _ _ _ _ _ hp).eqTrans
    (rem_add_congr (Common.pos_of_two_le hp) (.eqRefl _) (scale_row _ _ _ _ _ _ _ hp))

theorem rem_step (p u v j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (rem u p + j * rem v p) p ≐ rem (u + j * v) p := by
  have pos := Common.pos_of_two_le hp
  exact rem_add_congr pos (rem_rem' _ pos) (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos))

theorem product_step (p N s a w u v l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] column p N w l i ≐ step p N (column p N u l i) (column p N v l i) j) :
    Γ ⊢[PRAAx] rem (cell p N (product p N s a w) l i i) p ≐
      rem (cell p N (product p N s a u) l i i + j * cell p N (product p N s a v) l i i) p := by
  refine (rem_eq_of_eq_rem (Common.pos_of_two_le hp) (product_cell _ _ _ _ _ _ _ _ hp hl hi hi)).eqTrans ?_
  ipra_rw [h,product_cell _ _ _ _ _ _ _ _ hp hl hi hi,product_cell _ _ _ _ _ _ _ _ hp hl hi hi]
    using [subst_rowValue,subst_cell,subst_column]
  exact (row_step _ _ _ _ _ _ _ _ hp).eqTrans (rem_step _ _ _ _ hp).eqSymm

#print axioms sum_step
#print axioms product_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
