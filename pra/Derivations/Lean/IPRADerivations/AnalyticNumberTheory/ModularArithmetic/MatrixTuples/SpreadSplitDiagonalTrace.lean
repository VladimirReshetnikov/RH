import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPairing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitDiagonalEdge
import IPRADerivations.Foundations.EigenvalueBound

/-! Sum the edge identity first along a row, then along
the diagonal, and finally over all places. The resulting
trace is multiplied by the scalar modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

def phase (p r k s x : PTm n) :=
  tracePair p (dimension r k) s (chainForm p r k s) (block p r k s (slot p r k s x))

ipra_subst phase

theorem scale_sum (T : PTm 2) (p m a x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (inst2 T (var 0) (Syn.shift y)) (Syn.shift p) ≐
        rem (Syn.shift a * inst2 T (var 0) (Syn.shift x)) (Syn.shift p))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF T) m y) p ≐ rem (a * ap2 (sumF T) m x) p := by
  refine Prf.eqTrans ?_ (congrAp2 remF (sum_scale T m a x) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hi]
  ipra_rw [mB_at] using [subst_inst2]
  exact h.allOpen.wk.impE hi

theorem scale_diagonal (p r k s a x y l i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a) (h : Γ ⊢[PRAAx] linked p (dimension r k) s r k a x y)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i (dimension r k)) :
    let N := dimension r k
    let B := chainForm p r k s
    Γ ⊢[PRAAx] rem (cell p N (product p N s B y) l i i) p ≐
      rem (a * cell p N (product p N s B x) l i i) p := by
  intro N B
  have pos := Common.pos_of_two_le hp
  refine (rem_eq_of_eq_rem pos (product_cell _ _ _ _ _ _ _ _ hp hl hi hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_mul_congr pos (.eqRefl _)
    (rem_eq_of_eq_rem pos (product_cell _ _ _ _ _ _ _ _ hp hl hi hi))).eqSymm
  dsimp only [N,B,rowValue]
  refine scale_sum factorBody _ _ _ _ _ hp ?_
  ipra_enter [hj] with [hp,ha,h,hl,hi] using [subst_rowData,subst_column,subst_chainForm,
    subst_dimension,subst_isUnit,subst_linked]
  ipra_rw [factor_at,factor_at,column_digit _ _ _ _ _ _ hp hj,column_digit _ _ _ _ _ _ hp hj,
    chain_value _ _ _ _ _ _ _ hp hl hi hj] using [subst_inst2,subst_cell,subst_digit,subst_column]
  exact factor_scale _ _ _ _ _ _ _ _ hp ha (linked_entry _ _ _ _ _ _ _ _ _ _ _ hp h hl hj hi)

theorem scale_place (p r k s a x y l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a) (h : Γ ⊢[PRAAx] linked p (dimension r k) s r k a x y)
    (hl : Γ ⊢[PRAAx] lt l s) :
    let N := dimension r k
    let B := chainForm p r k s
    Γ ⊢[PRAAx] rem (diagonalSum p N (product p N s B y) l) p ≐
      rem (a * diagonalSum p N (product p N s B x) l) p := by
  refine scale_sum diagonalEntry _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp,ha,h,hl] using [subst_args,subst_product,subst_dimension,
    subst_isUnit,subst_linked,subst_chainForm]
  ipra_rw [diagonal_at,diagonal_at] using [subst_inst2,subst_cell]
  exact scale_diagonal _ _ _ _ _ _ _ _ _ hp ha h hl hi

theorem scale_trace (p r k s a x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a) (h : Γ ⊢[PRAAx] linked p (dimension r k) s r k a x y) :
    let N := dimension r k
    let B := chainForm p r k s
    Γ ⊢[PRAAx] tracePair p N s B y ≐ rem (tracePair p N s B x * a) p := by
  intro N B
  have pos := Common.pos_of_two_le hp
  refine Prf.eqTrans ?_ (congrAp2 remF (mul_comm _ _) (.eqRefl _))
  refine Prf.eqTrans ?_ (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos)).eqSymm
  unfold N B
  refine scale_sum traceBody _ _ _ _ _ hp ?_
  ipra_enter [hl] with [hp,ha,h] using [subst_product,subst_dimension,subst_isUnit,subst_linked,
    subst_chainForm]
  ipra_rw [trace_at,trace_at] using [subst_inst2,subst_diagonalSum]
  exact scale_place _ _ _ _ _ _ _ _ hp ha h hl

#print axioms scale_diagonal
#print axioms scale_place
#print axioms scale_trace

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
