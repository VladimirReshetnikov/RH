import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselSweep

/-! Evaluate one flattened coordinate of the weighted sum
using the raw covariance identities before projection. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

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
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened)
open SpreadClassPairing (combination subst_combination entry_at entries combination_at)
open SpreadGramError (inner mixed_at vector subst_vector vector_at)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem flat_at {H A d g t : PTm n} (h : Γ ⊢[PRAAx] flattened H A d g)
    (ht : Γ ⊢[PRAAx] lt t (d*d)) :
    Γ ⊢[PRAAx] cell H g t ≐ slot A d t := by
  ipra_elim h at t with [ht] using [flattened,subst_slot,subst_cell]

theorem sweep_row (X T : PTm 2) (H G d V x y t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] lt t (d*d))
    (h : Γ ⊢[PRAAx] covariance T H V G d y) :
    Γ ⊢[PRAAx] cell (rightMap (weights X G x) H one G (d*d)) zero t ≐
      slot (rightMap V (combination X T G d x y) d d d) d t := by
  have pos := Common.pos_of_one_le hd
  have hr := (div_mod_at (x := t) pos).andE₂
  have hj := Division.quo_lt_of_lt_mul pos ht
  refine (right_map_cell _ _ _ _ _ _ _ (le_refl one) ht).eqTrans (Prf.eqTrans ?_
    (sweep_left X T _ _ _ _ _ _ _ hr hj))
  unfold scalarDot
  ipra_qsum_congr [hg] with [hr,hj,ht] using [subst_weights,subst_scalarData,subst_args]
  have e := h.allOpen.wk.impE hg
  have a := flat_at e ht
  have e' := a.eqTrans (right_map_cell _ _ _ _ _ _ _ hr hj)
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (weights_at X _ _ _ hg) e').eqTrans ?_)
  unfold scalarDot
  ipra_qsum_congr [hk] using [subst_scalarData,subst_point,subst_args]
  exact (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _)).eqTrans (sweep_at X T _ _ _ _ _ _ _).eqSymm

#print axioms sweep_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
