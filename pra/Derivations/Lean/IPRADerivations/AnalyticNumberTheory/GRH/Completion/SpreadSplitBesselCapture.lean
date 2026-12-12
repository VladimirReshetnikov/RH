import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPull

/-! A projected Gram matrix contains only one copy of the
projection. The orthogonality needed here concerns the combined
operator, with no separate conditions on its summands. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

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
open SpreadMatrixTrace (chain pre post assoc flip reverse_product star)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalConjugation (point_mul)
open SpreadGramError (real_natural)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem capture (L H M d : PTm n) (hl : Γ ⊢[PRAAx] orthogonal L M) :
    let W := rightMap L H M M d
    Γ ⊢[PRAAx] same (gram W M d) (rightMap (adjoint H M d) W d M d) d d := by
  intro W
  let V := adjoint H M d
  have a := chain (reverse_product L H M M d) (pre V d hl.andE₁)
  have fixed := chain (flip (assoc (Γ := Γ) L L H M M M d)) (post H d hl.andE₂)
  exact chain (post W d a) (chain (assoc V L W d M M d) (pre V d fixed))

theorem capture_amplitude (X D : PTm 2) (H G M d x y : PTm n)
    (hl : Γ ⊢[PRAAx] orthogonal (combination X D G M x y) M) :
    Γ ⊢[PRAAx] same (gram (rightMap (combination X D G M x y) H M M d) M d)
      (combination X (amplitude D) G d x (frameData H M d y)) d d :=
  chain (capture _ _ _ _ hl) (amplitude_sum _ _ _ _ _ _ _ _)

def stretch (H M d a : PTm n) :=
  GaussianRationalFiberVandermonde.table scaledEntry M d (pairT a H)

ipra_subst stretch [GaussianRationalFiberVandermonde.subst_table]

theorem stretch_at (H M d a i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (stretch H M d a) i j ≐ qmul (naturalPoint a) (cell H i j) := by
  refine (GaussianRationalFiberVandermonde.table_lookup scaledEntry _ _ _ _ _ hi hj).eqTrans ?_
  simp only [scaledEntry,subst_qmul,subst_naturalPoint,subst_cell,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  refine qmul_congr ?_ ?_
  · ipra_congr (naturalPoint (var 0) : PTm 1) with [fst_pair a H]
  · ipra_rw [snd_pair a H] using [subst_cell]

#print axioms capture_amplitude
#print axioms stretch_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
