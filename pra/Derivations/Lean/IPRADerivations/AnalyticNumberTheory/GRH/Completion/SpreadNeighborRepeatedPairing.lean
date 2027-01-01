import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianRepeatedColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisFrame

/-! The pairing of two repeated frames is the repeated pairing.
A common block contributes the original finite sum once. Columns
in separate blocks have zero pairing term by term. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedColumns

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalBlockSums (blockBody blockTotal sum_blocks)
open GaussianRationalMatrixFiniteSums (scalarBody)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMonicReconstruction (spikeData subst_spikeData spikeBody spike_body_at
  spike_sum active_on spike_hit spike_miss)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadOrthogonalProjector (adjoint subst_adjoint product_canonical)
open SpreadNeighborRepeatedTrace (tiles subst_tiles)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r i j : PTm n}

theorem distinct (U H b : PTm n) (hi : Γ ⊢[PRAAx] lt i (m*r)) (hj : Γ ⊢[PRAAx] lt j (m*r))
    (d : Γ ⊢[PRAAx] neg (quo i m ≐ quo j m)) :
    Γ ⊢[PRAAx] blockTotal scalarBody b r (data U H b m r i j) ≐ qzero := by
  apply GaussianRationalMatrixFiniteSums.sum_zero_of_terms
  ipra_enter [hk] with [hi,hj,d] using [subst_data,subst_qzero]
  refine outside _ _ _ hk hi hj ?_
  ipra_rcases eq_or_ne (var 0) (quo (Syn.shift i) (Syn.shift m)) as e | e with [d]
  · apply Prf.orI₂
    ipra_rw [e]
    exact d
  · exact Prf.orI₁ e

theorem shared (U H b : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (m*r))
    (hj : Γ ⊢[PRAAx] lt j (m*r)) (d : Γ ⊢[PRAAx] quo i m ≐ quo j m) :
    Γ ⊢[PRAAx] blockTotal scalarBody b r (data U H b m r i j) ≐
      cell (rightMap (adjoint U b m) H m b m) (rem i m) (rem j m) := by
  have h := Common.pos_of_one_le hm
  have u : Γ ⊢[PRAAx] lt (rem i m) m := (div_mod_at h).andE₂
  have v : Γ ⊢[PRAAx] lt (rem j m) m := (div_mod_at h).andE₂
  have f := Division.quo_lt_of_lt_mul h hi
  refine Prf.eqTrans ?_ ((spike_sum (quo i m) _ r (product_canonical _ _ _ _ _ _ _ u v)).eqTrans
    (active_on _ _ _ f))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hm,hi,hj,d] using [subst_data,subst_spikeData,subst_cell,subst_rightMap,subst_adjoint]
  refine Prf.eqTrans ?_ (spike_body_at _ _ _).eqSymm
  ipra_rcases eq_or_ne (var 0) (quo (Syn.shift i) (Syn.shift m)) as e | e with [hm,hi,hj,d,hk]
  · exact (inside _ _ _ hm hk hi hj e (e.eqTrans d)).eqTrans (spike_hit _ _ _ e).eqSymm
  · exact (outside _ _ _ hk hi hj (.orI₁ e)).eqTrans (spike_miss _ _ _ e).eqSymm

theorem pairing (U H b r : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (rightMap (adjoint (copies U b m r) (b*r) (m*r))
      (copies H b m r) (m*r) (b*r) (m*r)) (tiles (rightMap (adjoint U b m) H m b m) m (m*r))
      (m*r) (m*r) := by
  ipra_enter [hi,hj] with [hm] using [subst_cell,subst_rightMap,subst_copies,subst_adjoint,subst_tiles]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((sum_blocks scalarBody _ _ _).eqTrans
    (Prf.eqTrans ?_ (SpreadNeighborRepeatedTrace.read _ _ hi hj).eqSymm))
  let m' := Syn.shift (Syn.shift m)
  ipra_rcases eq_or_ne (quo (var 1) m') (quo (var 0) m') as e | e with [hm,hi,hj]
  · exact (shared _ _ _ hm hi hj e).eqTrans (sel_one (eqb_of_eq e)).eqSymm
  · exact (distinct _ _ _ hi hj e).eqTrans (sel_zero (eqb_of_ne e)).eqSymm

#print axioms pairing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedColumns
