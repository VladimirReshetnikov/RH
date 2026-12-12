import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramRelation

/-! A decomposition C + h D = b I at the entry level gives the
corresponding identity after multiplication by any projector and
taking traces. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData delta_body_at deltaSum)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadMatrixTrace (tr diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def part (C D d b h i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ relation (Syn.shift b) (Syn.shift h)
    (cell (Syn.shift C) (Syn.shift i) (var 0)) (cell (Syn.shift D) (Syn.shift i) (var 0))
    (delta (Syn.shift i) (var 0)))

def decomposition (C D d b h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ part (Syn.shift C) (Syn.shift D) (Syn.shift d)
    (Syn.shift b) (Syn.shift h) (var 0))

ipra_subst part [Syn.subst_shift,Syn.shift_subst]
ipra_subst decomposition [Syn.subst_shift,Syn.shift_subst]

private def column : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

private theorem column_at (Q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 column i (pairT Q j) ≐ cell Q i j := by
  ipra_eval [column,subst_cell]

theorem apply_row (C D d b h Q i : PTm n)
    (e : Γ ⊢[PRAAx] decomposition C D d b h) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] relation b h (cell (rightMap C Q d d d) i i)
      (cell (rightMap D Q d d d) i i) (cell Q i i) := by
  have r : Γ ⊢[PRAAx] part C D d b h i := by
    ipra_elim e at i with [hi] using [decomposition,subst_part]
  have diag : Γ ⊢[PRAAx] qmul b (deltaSum column d i (pairT Q i)) ≐ qmul b (cell Q i i) :=
    (qmul_congr (.eqRefl _) (GaussianRationalMatrixFiniteSums.sum_delta _ _ _ _ hi)).eqTrans
      ((qmul_recode_right _ _).eqTrans (qmul_congr (.eqRefl _) (column_at _ _ _)))
  ipra_rw [right_map_cell C Q d d d i i hi hi,right_map_cell D Q d d d i i hi hi] using [subst_relation]
  refine Prf.eqTrans ?_ diag
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_scalarData]
  ipra_rw [scalar_body_at,scalar_body_at,delta_body_at,column_at] using [subst_relation,
    GaussianRationalHorner.subst_qmul]
  exact times _ _ _ _ _ _ (r.allOpen.wk.impE hj)

theorem trace_relation (C D d b h Q : PTm n) (e : Γ ⊢[PRAAx] decomposition C D d b h) :
    Γ ⊢[PRAAx] relation b h (tr (rightMap C Q d d d) d) (tr (rightMap D Q d d d) d) (tr Q d) := by
  unfold tr
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [e] using [subst_decomposition,subst_rightMap]
  simp only [diagonal_at]
  exact apply_row _ _ _ _ _ _ _ e hi

#print axioms trace_relation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
