import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal

/-! # Entrywise bounds for rectangular Gaussian matrix products -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace (same subst_same read)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open QSumTactics (qsum_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y m k s A B C D : PTm n}

theorem radius_of_same (e : Γ ⊢[PRAAx] same X Y m s) (h : Γ ⊢[PRAAx] radius Y m s A B) :
    Γ ⊢[PRAAx] radius X m s A B := by
  unfold radius columnRadius
  ipra_enter [hj,hi] with [e,h] using [subst_same,subst_radius,subst_bounded,subst_cell]
  ipra_rw [read e hi hj] using [subst_bounded]
  exact radius_at h hi hj

theorem radius_product (hb : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one D)
    (x : Γ ⊢[PRAAx] radius X m k A B) (y : Γ ⊢[PRAAx] radius Y k s C D) :
    Γ ⊢[PRAAx] radius (rightMap X Y m k s) m s (k*(A*C)) (B*D) := by
  unfold radius columnRadius
  ipra_enter [hj,hi] with [hb,hd,x,y] using [subst_radius,subst_bounded,subst_cell,subst_rightMap]
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hi hj] using [subst_bounded]
  refine qsum_bounded scalarBody _ _ _ _ (Common.one_le_mul _ _ hb hd) ?_
  ipra_enter [hj'] with [hb,hd,x,y,hi,hj] using [subst_inst2,subst_scalarData,subst_bounded,subst_radius]
  ipra_rw [scalar_body_at] using [subst_bounded]
  exact bounded_product _ _ _ _ _ _ hb hd (radius_at x hi hj') (radius_at y hj' hj)

#print axioms radius_product
#print axioms radius_of_same

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
