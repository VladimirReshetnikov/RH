import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramTraceRelation

/-! Additivity of the trace after restricting a sum of Gram tables
to a source projector. The input relation uses unit coefficients so
the same summation rule applies to each of the three products. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (canonical qmul qadd)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadMatrixTrace (tr diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitRow (A B C d i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ relation qone qone
    (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (Syn.shift i) (var 0))
    (cell (Syn.shift C) (Syn.shift i) (var 0)))

def split (A B C d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ splitRow (Syn.shift A) (Syn.shift B)
    (Syn.shift C) (Syn.shift d) (var 0))

ipra_subst splitRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst split [Syn.subst_shift,Syn.shift_subst]

private theorem unit_mul (x : PTm n) (h : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul qone x ≐ x := by
  ipra_gauss_eq with [h]

private theorem unit_trace (A d : PTm n) :
    Γ ⊢[PRAAx] qmul qone (tr A d) ≐ tr A d :=
  unit_mul _ (sum_canonical _ _ _)

theorem split_diagonal (A B C d Q i : PTm n)
    (e : Γ ⊢[PRAAx] split A B C d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] relation qone qone (cell (rightMap A Q d d d) i i)
      (cell (rightMap B Q d d d) i i) (cell (rightMap C Q d d d) i i) := by
  have r : Γ ⊢[PRAAx] splitRow A B C d i := by
    ipra_elim e at i with [hi] using [split,subst_splitRow]
  ipra_rw [right_map_cell A Q d d d i i hi hi,right_map_cell B Q d d d i i hi hi,
    right_map_cell C Q d d d i i hi hi] using [subst_relation]
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_scalarData,subst_qone]
  ipra_rw [scalar_body_at,scalar_body_at,scalar_body_at] using [subst_relation]
  exact times _ _ _ _ _ _ (r.allOpen.wk.impE hj)

theorem split_trace (A B C d Q : PTm n) (e : Γ ⊢[PRAAx] split A B C d) :
    Γ ⊢[PRAAx] qadd (tr (rightMap A Q d d d) d) (tr (rightMap B Q d d d) d) ≐
      tr (rightMap C Q d d d) d := by
  refine (qadd_congr (.eqRefl _) (unit_trace _ _).eqSymm).eqTrans (Prf.eqTrans ?_ (unit_trace _ _))
  unfold tr
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [e] using [subst_split,subst_rightMap,subst_qone]
  simp only [diagonal_at]
  exact split_diagonal _ _ _ _ _ _ e hi

#print axioms split_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
