import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProducts

/-! Weighted sums on a rectangle. This lets the group act on
an amplitude with an arbitrary number of columns, including
when the source and target dimensions differ. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (same subst_same read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weighted_row (X B : PTm 2) (W G d x y i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d) ⟶
    cell (Syn.shift W) (Syn.shift i) (var 0) ≐ SpreadGramError.inner X (entries B)
      (Syn.shift G) (Syn.shift x) (pairT (Syn.shift i) (pairT (var 0) (Syn.shift y))))

def weighted (X B : PTm 2) (W G M d x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ weighted_row X B (Syn.shift W) (Syn.shift G)
    (Syn.shift d) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst weighted_row [Syn.subst_shift,Syn.shift_subst]
ipra_subst weighted [Syn.subst_shift,Syn.shift_subst]

theorem weighted_at {X B : PTm 2} {W G M d x y i j : PTm n}
    (h : Γ ⊢[PRAAx] weighted X B W G M d x y)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell W i j ≐ SpreadGramError.inner X (entries B) G x (pairT i (pairT j y)) := by
  have a : Γ ⊢[PRAAx] weighted_row X B W G d x y i := by
    ipra_elim h at i with [hi] using [weighted,subst_weighted_row]
  ipra_elim a at j with [hj] using [weighted_row,subst_cell,subst_inner]

theorem weighted_left (X B : PTm 2) (W V G M d L x y i j : PTm n)
    (h : Γ ⊢[PRAAx] weighted X B W G M d x y)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst (sweep X B) G M (args x V i j y) ≐
      cell (rightMap V W L M d) i j := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hk] with [h,hj] using [subst_scalarData,subst_weighted,subst_args]
  refine Prf.eqTrans ?_ ((scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (weighted_at h hk hj))).eqSymm
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] using [subst_cell,subst_args]
  exact (sweep_at X B _ _ _ _ _ _ _).eqTrans ((GaussianRationalPowerAlgebra.commute_nested _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (combo_at _ _ _ _ _ _ _).eqSymm))

#print axioms weighted_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
