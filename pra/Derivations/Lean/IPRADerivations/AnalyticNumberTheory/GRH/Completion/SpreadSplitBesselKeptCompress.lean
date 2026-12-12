import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptStages

/-! Compute the second retained projector directly in the smaller
space. Use the original amplitudes on the adjoint of the first
compression, with no choice of new coefficient data. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixTrace (same subst_same read chain pre post flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram product_canonical)
open SpreadGramError (removed subst_removed residual_at unit_cells unit_star unit_right unit_at)
open SpreadInducedAction (coisometry subst_coisometry induced identity_at same_self)
open SpreadGramError (residual subst_residual sub_congr apply_residual)
open SpreadIsometryPairing (absorb_left)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadClassPairing (combination)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem invert {a b c d : PTm n} (e : Γ ⊢[PRAAx] b ≐ qsub a c)
    (f : Γ ⊢[PRAAx] a ≐ d) (hc : Γ ⊢[PRAAx] canonical c) :
    Γ ⊢[PRAAx] qsub d b ≐ c := by
  refine (sub_congr f.eqSymm e).eqTrans ?_
  ipra_gauss_eq with [hc]

theorem induced_keep (S L B K M : PTm n)
    (hs : Γ ⊢[PRAAx] coisometry S K M)
    (e : Γ ⊢[PRAAx] same (induced S L K M) B K K) :
    Γ ⊢[PRAAx] same (keep B K) (induced S (keep L M) K M) K K := by
  let A := adjoint S K M
  let C := induced S (keep L M) K M
  have h : Γ ⊢[PRAAx] same B (SpreadGramError.residual (rightMap S A K M K) C K K) K K :=
    chain (flip e) (chain (flip (pre S K (removed_keep L A M K)))
      (apply_residual S A _ C K M K (same_self _ _ _)))
  dsimp only [A,C,induced] at h
  unfold same SpreadMatrixTrace.row induced
  ipra_enter [hi,hj] with [hs,h] using [subst_coisometry,subst_cell,SpreadGramError.subst_residual,subst_keep,
    subst_rightMap,subst_same,subst_adjoint]
  have f := (recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)).eqSymm.eqTrans
    (identity_at _ _ _ _ hs hi hj)
  exact (keep_at _ _ _ _ hi hj).eqTrans (invert
    ((read h hi hj).eqTrans (residual_at _ _ _ _ _ _ hi hj)) f
    (product_canonical _ _ _ _ _ _ _ hi hj))

theorem compressed_keep (X D : PTm 2) (S G K M x y : PTm n)
    (hs : Γ ⊢[PRAAx] coisometry S K M) :
    let z := frameData (adjoint S K M) M K y
    let B := combination X (amplitude D) G K x z
    let L := combination X D G M x y
    Γ ⊢[PRAAx] same (keep B K) (induced S (keep L M) K M) K K :=
  induced_keep _ _ _ _ _ hs (chain (flip (absorb_left S _ K M K))
    (amplitude_sum X D (adjoint S K M) G M K x y))

#print axioms induced_keep
#print axioms compressed_keep

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
