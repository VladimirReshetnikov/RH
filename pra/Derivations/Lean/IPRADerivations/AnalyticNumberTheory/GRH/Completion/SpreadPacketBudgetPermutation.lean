import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionColumns

/-! The source permutation acts on exactly one index of the Gram matrix. The second adjoint recoding cancels on the Kronecker delta entries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open GaussianRationalConjugation (point_congr)
open SpreadPacketAction (sourceOperator source_at)
open SpreadRestriction (select entry subst_select)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint involution)
open SpreadMatrixTrace (same read)
open SpreadProjectedOrbit (principal principal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_matrix (v : PTm 2) (d g y : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (inst2 (sourceOperator v) g (pairT d y)) d d)
      (select v d d (pairT g y)) d d := by
  ipra_rw [source_at v d g y] using [SpreadMatrixTrace.subst_same,subst_adjoint]
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_cell,subst_select,subst_adjoint]

  have e := entry v _ _ (pairT (Syn.shift (Syn.shift g)) (Syn.shift (Syn.shift y))) _ _ hi hj
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans ((point_congr (adjoint_at _ _ _ _ _ hi hj)).eqTrans
    ((involution _).eqTrans ?_))
  exact (recode_congr e).eqTrans ((recode_eq _ (delta_canonical _ _)).eqTrans e.eqSymm)

theorem principal_cell (v : PTm 2) (d g y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (inst2 (principal (sourceOperator v)) g (pairT d (pairT d y))) i j ≐
      delta (inst2 v i (pairT g y)) j := by
  ipra_rw [principal_at] using [subst_cell]
  exact (read (source_matrix v d g y) hi hj).eqTrans (entry v _ _ _ _ _ hi hj)

#print axioms source_matrix
#print axioms principal_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
