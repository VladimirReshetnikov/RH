import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWordMotion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitLayout
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitStepTrace

/-! Translating the word translates every matrix column. There
is no injectivity hypothesis on the address program, and any
number of matrix entries may be fixed at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 242000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem column_step (D : PTm 3) (p N s m u v z l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p m)) (hv : Γ ⊢[PRAAx] lt v (pw p m))
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] column p N (layout D p N s (step p m u v j) z) l i ≐
      step p N (column p N (layout D p N s u z) l i) (column p N (layout D p N s v z) l i) j := by
  let a := column p N (layout D p N s (step p m u v j) z) l i
  let b := step p N (column p N (layout D p N s u z) l i) (column p N (layout D p N s v z) l i) j
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift a) (var 0) ≐ digit (Syn.shift p) (Syn.shift b) (var 0)) := by
    unfold a b
    ipra_enter [hr] with [hp,hu,hv,hl,hi] using [subst_digit,subst_column,subst_layout,subst_step]
    refine (column_digit _ _ _ _ _ _ hp hr).eqTrans ((layout_cell _ _ _ _ _ _ _ _ _ hp hl hr hi).eqTrans ?_)
    refine (step_digit _ _ _ _ _ _ hp hu hv).eqTrans (Prf.eqSymm ?_)
    refine (read_step _ _ _ _ _ _ hp hr).eqTrans ?_
    exact congrAp2 remF (congrAdd
      ((column_digit _ _ _ _ _ _ hp hr).eqTrans (layout_cell _ _ _ _ _ _ _ _ _ hp hl hr hi))
      (congrMul (.eqRefl _) ((column_digit _ _ _ _ _ _ hp hr).eqTrans
        (layout_cell _ _ _ _ _ _ _ _ _ hp hl hr hi)))) (.eqRefl _)
  exact word_ext (le_trans Common.one_le_two hp) (column_lt _ _ _ _ _ hp) (step_lt _ _ _ _ _ hp)
    (e.allOpen.wk.impE .hyp0)

theorem layout_steps (D : PTm 3) (p N s m u v z j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p m)) (hv : Γ ⊢[PRAAx] lt v (pw p m)) :
    Γ ⊢[PRAAx] matrixSteps p N s (layout D p N s (step p m u v j) z)
      (layout D p N s u z) (layout D p N s v z) j := by
  unfold matrixSteps columnSteps
  ipra_enter [hl,hi] with [hp,hu,hv] using [subst_step,subst_column,subst_layout]
  exact column_step _ _ _ _ _ _ _ _ _ _ _ hp hu hv hl hi

theorem layout_pair (D : PTm 3) (p N s m a u v z j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p m)) (hv : Γ ⊢[PRAAx] lt v (pw p m)) :
    Γ ⊢[PRAAx] tracePair p N s a (layout D p N s (step p m u v j) z) ≐
      rem (tracePair p N s a (layout D p N s u z) + j * tracePair p N s a (layout D p N s v z)) p :=
  trace_step _ _ _ _ _ _ _ _ hp (layout_steps _ _ _ _ _ _ _ _ _ hp hu hv)

#print axioms layout_steps
#print axioms layout_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
