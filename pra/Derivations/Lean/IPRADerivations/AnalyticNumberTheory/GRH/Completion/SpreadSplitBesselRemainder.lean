import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeTiles

/-! Recover the uncorrected model from the amplitude and the
complementary terms alone. The full table E is stored in the
inverse orientation, so its adjoint is the actual residual. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open SpreadGramError (centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read chain flip pre post)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadRestriction (inclusion subst_inclusion)
open GaussianRationalPermutationSum (range_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalConjugation (point)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def remainderModel (A E : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  let x := sndT (var 1)
  centered (inst2 A (var 0) (fstT x)) (adjoint (inst2 E (var 0) (sndT x)) d d) d d

theorem remainder_at (A E : PTm 2) (g d a h : PTm n) :
    Γ ⊢[PRAAx] inst2 (remainderModel A E) g (rawData d a h) ≐
      centered (inst2 A g a) (adjoint (inst2 E g h) d d) d d := by
  change Γ ⊢[PRAAx] Syn.subst ![g,rawData d a h] (remainderModel A E) ≐ _
  simp only [remainderModel,rawData,subst_centered,subst_adjoint,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have w := snd_pair (Γ := Γ) d (pairT a h)
  ipra_congr (centered (var 0) (adjoint (var 1) (var 2) (var 2)) (var 2) (var 2) : PTm 3)
    with [congrInst2 A (Prf.eqRefl g) w.fstE,congrInst2 E (Prf.eqRefl g) w.sndE,fst_pair d (pairT a h)]

private theorem restore (d x y : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] point y ≐ qsub x (qmul (naturalPoint d) (quotient d x (point y))) := by
  unfold quotient unitFraction
  ipra_gauss_eq with [hd]

theorem remainder_raw (A E d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let T := adjoint E d d
    Γ ⊢[PRAAx] same T (raw A (centered A T d d) d) d d := by
  dsimp only
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hd] using [subst_centered,subst_raw,subst_adjoint,subst_cell]
  refine Prf.eqTrans ?_ (raw_at _ _ _ _ _ hi hj).eqSymm
  refine Prf.eqTrans ?_ (sub_congr (.eqRefl _) (qmul_congr (.eqRefl _)
    (centered_at _ _ _ _ _ _ hi hj).eqSymm))
  ipra_rw [adjoint_at _ _ _ _ _ hj hi] using [subst_qmul,subst_qsub,SpreadGramError.subst_quotient]
  exact restore _ _ _ hd

private theorem remainder_same (A E T U d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (x : Γ ⊢[PRAAx] T ≐ adjoint E d d)
    (y : Γ ⊢[PRAAx] U ≐ centered A (adjoint E d d) d d) :
    Γ ⊢[PRAAx] same T (raw A U d) d d := by
  ipra_rw [x,y] using [subst_same,subst_raw]
  exact remainder_raw _ _ _ hd

theorem remainder_errors (A E : PTm 2) (G d a h : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] errors A (remainderModel A E) (stars E) G d a (rawData d a h) (pairT d h) := by
  unfold errors
  ipra_enter [_hg] with [hd] using [subst_rawData,subst_same,subst_centered,subst_dilate]
  ipra_scope g sh Δ shifting [d,a,h]
  exact remainder_same _ _ _ _ _ hd (stars_at E g d' h') (remainder_at A E g d' a' h')

#print axioms remainder_raw
#print axioms remainder_errors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
