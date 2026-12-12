import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassDensity

/-! Taking a linear observation commutes with repeating a square
block. Prove this on the actual quotient/remainder encoding,
including mixed-block entries and incomplete final blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborObservation
open SpreadNeighborObservation.Basis (traces functional traceMatrix subst_traceMatrix traceTargets)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open SpreadNeighborRepeatedTrace (tile tiles subst_tile subst_tiles)
open GaussianRationalSyntheticDivision (qmul_zero_right)

def tiled (T : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  tiles (inst2 T (var 0) (sndT (var 1))) (fstT u) (sndT u)

theorem tiled_at (T : PTm 2) (ℓ m d z : PTm n) :
    Γ ⊢[PRAAx] inst2 (tiled T) ℓ (grid m d z) ≐ tiles (inst2 T ℓ z) m d := by
  ipra_eval [tiled,grid,subst_tiles]
  have h : Γ ⊢[PRAAx] inst2 T ℓ (sndT (grid m d z)) ≐ inst2 T ℓ z :=
    congrInst2 _ (.eqRefl _) (snd_pair _ _)
  change Γ ⊢[PRAAx] tiles (inst2 T ℓ (sndT (grid m d z))) m d ≐ _
  ipra_rw [h] using [subst_tiles]

theorem entry (T W : PTm 2) (ℓ m d z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst2 (body (tiled T) (lifted W)) ℓ (pos i j (grid m d z)) ≐
      qmul (inst2 W ℓ z) (tile (inst2 T ℓ z) m i j) := by
  refine (body_at _ _ _ _ _ _).eqTrans (qmul_congr (SpreadNeighborObservation.lifted_at _ _ _ _ _) ?_)
  ipra_rw [tiled_at] using [subst_cell]
  exact SpreadNeighborRepeatedTrace.read _ _ hi hj

theorem on_tiles (T W : PTm 2) (O m d f z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (e : Γ ⊢[PRAAx] observes T W O m f z) :
    Γ ⊢[PRAAx] observes (tiled T) (lifted W) (tiles O m d) d f (grid m d z) := by
  ipra_enter [hi,hj] with [hm,e] using
    [subst_cell,subst_observes,subst_tiles,subst_combination,subst_grid]
  refine (SpreadNeighborRepeatedTrace.read _ _ hi hj).eqTrans ?_
  ipra_rcases eq_or_ne (quo (Syn.shift (var 0)) (Syn.shift (Syn.shift m)))
    (quo (var 0) (Syn.shift (Syn.shift m))) as h | h with [hm,e,hi,hj]
  · have p := Common.pos_of_one_le hm
    refine (sel_one (eqb_of_eq h)).eqTrans ((read e (div_mod_at p).andE₂ (div_mod_at p).andE₂).eqTrans ?_)
    unfold combination
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [_hℓ] with [hi,hj,h] using [subst_pos,subst_grid]
    exact (body_at _ _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (sel_one (eqb_of_eq h)).eqSymm).eqTrans
      (entry _ _ _ _ _ _ _ _ hi hj).eqSymm)
  · refine (sel_zero (eqb_of_ne h)).eqTrans (Prf.eqSymm ?_)
    refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_
    ipra_enter [_hℓ] with [hi,hj,h] using [subst_pos,subst_grid]
    exact (entry _ _ _ _ _ _ _ _ hi hj).eqTrans
      ((qmul_congr (.eqRefl _) (sel_zero (eqb_of_ne h))).eqTrans (qmul_zero_right _))

#print axioms on_tiles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
