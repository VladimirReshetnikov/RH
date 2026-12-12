import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceProductTerms

/-! In the other order, summing over the equation index
recovers an observed matrix entry times one entry of X.
Swapping the order of multiplication treats both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pre (T W : PTm 2) (O X d f z i j k : PTm n)
    (e : Γ ⊢[PRAAx] observes T W O d f z)
    (hk : Γ ⊢[PRAAx] lt k d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] row (panel true T W) k f (pos i j (grid X d z)) ≐
      inst2 scalarBody k (scalarData X O i j) := by
  refine Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (read e hk hj).eqSymm)
  refine Prf.eqTrans ?_ (sum_multiply (body T W) _ _ _)
  unfold row
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [_hl] using [subst_pos,subst_grid,subst_cell]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((panel_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm))
  exact (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _)).eqTrans
    ((commute_nested _ _ _).eqTrans (qmul_congr (.eqRefl _) (body_at _ _ _ _ _ _).eqSymm))

theorem post (T W : PTm 2) (O X d f z i j k : PTm n)
    (e : Γ ⊢[PRAAx] observes T W O d f z)
    (hi : Γ ⊢[PRAAx] lt i d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] row (panel false T W) k f (pos i j (grid X d z)) ≐
      inst2 scalarBody k (scalarData O X i j) := by
  refine Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ ((qmul_congr (.eqRefl _) (read e hi hk).eqSymm).eqTrans (qmul_commutative _ _))
  refine Prf.eqTrans ?_ (sum_multiply (body T W) _ _ _)
  unfold row
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [_hl] using [subst_pos,subst_grid,subst_cell]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((panel_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm))
  exact (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_commutative _ _).eqTrans
      (qmul_congr (.eqRefl _) (body_at _ _ _ _ _ _).eqSymm)))

theorem rows (left : Bool) (T W : PTm 2) (O X d f z i j : PTm n)
    (e : Γ ⊢[PRAAx] observes T W O d f z)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst (panel left T W) d f (pos i j (grid X d z)) ≐
      cell (act left O X d) i j := by
  refine Prf.eqTrans ?_ (evaluate _ _ _ _ _ _ hi hj).eqSymm
  unfold GaussianRationalFubini.rowFirst
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [hk] with [e,hi,hj] using [subst_pos,subst_grid,subst_observes,subst_arg]
  rw [← GaussianRationalFubini.row_sum_body_at]
  refine (row_sum_at _ _ _ _).eqTrans ?_
  cases left
  · exact post _ _ _ _ _ _ _ _ _ _ e hi hk
  · exact pre _ _ _ _ _ _ _ _ _ _ e hk hj

#print axioms rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
