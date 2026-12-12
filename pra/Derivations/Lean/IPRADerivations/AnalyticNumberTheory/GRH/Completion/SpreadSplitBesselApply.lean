import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAmplitude

/-! Interchange the group sum with the matrix product on
the right. The result acts on the original columns. -/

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

def rightKernel (X D : PTm 2) : PTm 3 :=
  let a := var 2
  let b := sndT a
  let c := sndT b
  let u := sndT c
  qmul (point (inst2 X (var 0) (fstT a)))
    (qmul (cell (inst2 D (var 0) (sndT u)) (fstT c) (var 1)) (cell (fstT b) (var 1) (fstT u)))

theorem right_kernel_at (X D : PTm 2) (g k x H i j y : PTm n) :
    Γ ⊢[PRAAx] inst3 (rightKernel X D) g k (args x H i j y) ≐
      qmul (point (inst2 X g x)) (qmul (cell (inst2 D g y) i k) (cell H k j)) := by
  simp only [inst3,rightKernel,args,subst_point,subst_cell,subst_qmul,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have a := snd_pair (Γ := Γ) x (pairT H (pairT i (pairT j y)))
  refine qmul_congr (point_congr (congrInst2 X (.eqRefl _) (fst_pair _ _))) (qmul_congr ?_ ?_)
  · have e := congrInst2 D (.eqRefl g) a.sndE.sndE.sndE
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [e,a.sndE.fstE,Prf.eqRefl (Γ := Γ) k]
  · ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [a.fstE,Prf.eqRefl (Γ := Γ) k,a.sndE.sndE.fstE]

theorem apply_at (X D : PTm 2) (H G M d x y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (rightMap (combination X D G M x y) H M M d) i j ≐
      GaussianRationalFubini.rowFirst (rightKernel X D) G M (args x H i j y) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (GaussianRationalFubini.fubini _ _ _ _).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hk] with [hi] using [subst_scalarData,subst_combination,subst_args]
  refine (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (combination_at _ _ _ _ _ _ _ _ hi hk) (.eqRefl _)).eqTrans ?_)
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] using [subst_cell,subst_args]
  exact (qmul_congr (combo_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans (right_kernel_at X D _ _ _ _ _ _ _).eqSymm)

#print axioms apply_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
