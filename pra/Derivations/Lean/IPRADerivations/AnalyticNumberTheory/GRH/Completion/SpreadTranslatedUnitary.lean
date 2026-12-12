import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedCovariance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMatrixEquality

/-! Simultaneous left translation by an isometry preserves every
cross Gram entry, including the self Gram table of each block. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedUnitary

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open SpreadMatrixTrace (same subst_same row read chain post pre star reverse_product assoc)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadTranslatedTable (productAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isometry (U L : PTm n) := identityCells (gram U L L) L

ipra_subst isometry

theorem preserve (U X Y L d i j : PTm n) (hu : Γ ⊢[PRAAx] isometry U L)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] productAt (rightMap U X L L d) (rightMap U Y L L d) L d i j ≐
      productAt X Y L d i j := by
  have left := post (rightMap U Y L L d) d (reverse_product (Γ := Γ) U X L L d)
  have e := chain left (assoc (adjoint X L d) (adjoint U L L) (rightMap U Y L L d) d L L d)
  refine (read e hi hj).eqTrans ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell (adjoint X L d) Y d L d i j hi hj).eqSymm))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hu,hj] using [subst_isometry,subst_scalarData,subst_rightMap,subst_adjoint]
  have v := left_inverse_map_at (Syn.shift U) (adjoint (Syn.shift U) _ _) (Syn.shift Y) _ _ _ _ _ hu ht hj
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) v).eqTrans
    ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem moved (U A B X Y L d i j : PTm n) (hu : Γ ⊢[PRAAx] isometry U L)
    (hX : Γ ⊢[PRAAx] same A (rightMap U X L L d) L d)
    (hY : Γ ⊢[PRAAx] same B (rightMap U Y L L d) L d)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] productAt A B L d i j ≐ productAt X Y L d i j := by
  have e := chain (post B d (star hX)) (pre (adjoint (rightMap U X L L d) L d) d hY)
  exact (read e hi hj).eqTrans (preserve _ _ _ _ _ _ _ hu hi hj)

theorem moved_gram (U A X L d : PTm n) (hu : Γ ⊢[PRAAx] isometry U L)
    (hX : Γ ⊢[PRAAx] same A (rightMap U X L L d) L d) :
    Γ ⊢[PRAAx] same (gram A L d) (gram X L d) d d := by
  unfold same
  ipra_enter [hi] with [hu,hX] using [subst_isometry,subst_same,subst_rightMap,subst_gram]
  unfold row
  ipra_enter [hj] with [hu,hX,hi] using [subst_isometry,subst_same,subst_rightMap,subst_gram]
  exact moved _ _ _ _ _ _ _ _ _ hu hX hX hi hj

#print axioms moved_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedUnitary
