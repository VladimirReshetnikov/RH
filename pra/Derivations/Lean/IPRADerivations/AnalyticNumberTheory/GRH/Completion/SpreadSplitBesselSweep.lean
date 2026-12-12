import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselOrbit

/-! Move a common left action through the finite coefficient sum.
The rows of H list the translated errors in column-major order.
The action and the size of the list can both depend on the input. -/

set_option autoImplicit false
set_option maxHeartbeats 285000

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

def weights (X : PTm 2) (G x : PTm n) := adjoint (vector X G x) G one

def covariance (T : PTm 2) (H V G d y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let L := Syn.shift d
    flattened (Syn.shift H) (rightMap (Syn.shift V) (inst2 T (var 0) (Syn.shift y)) L L L) L (var 0))

ipra_subst weights
ipra_subst covariance [Syn.subst_shift,Syn.shift_subst]

def sweep (X T : PTm 2) : PTm 3 :=
  let a := var 2
  let b := sndT a
  let c := sndT b
  let u := sndT c
  qmul (point (inst2 X (var 0) (fstT a)))
    (qmul (cell (fstT b) (fstT c) (var 1)) (cell (inst2 T (var 0) (sndT u)) (var 1) (fstT u)))

def args (x V r j y : PTm n) := pairT x (pairT V (pairT r (pairT j y)))

ipra_subst args

theorem sweep_at (X T : PTm 2) (g k x V r j y : PTm n) :
    Γ ⊢[PRAAx] inst3 (sweep X T) g k (args x V r j y) ≐
      qmul (point (inst2 X g x)) (qmul (cell V r k) (cell (inst2 T g y) k j)) := by
  simp only [inst3,sweep,args,subst_point,subst_cell,subst_qmul,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have a := snd_pair (Γ := Γ) x (pairT V (pairT r (pairT j y)))
  refine qmul_congr (point_congr (congrInst2 X (.eqRefl _) (fst_pair _ _))) (qmul_congr ?_ ?_)
  · ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [a.fstE,a.sndE.fstE,Prf.eqRefl (Γ := Γ) k]
  · have e := congrInst2 T (.eqRefl g) a.sndE.sndE.sndE
    ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [e,Prf.eqRefl (Γ := Γ) k,a.sndE.sndE.fstE]

theorem weights_at (X : PTm 2) (G x g : PTm n) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] cell (weights X G x) zero g ≐ point (inst2 X g x) :=
  (adjoint_at _ _ _ _ _ hg (le_refl one)).eqTrans (point_congr (vector_at _ _ _ _ hg))

theorem sweep_left (X T : PTm 2) (G d V x y r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst (sweep X T) G d (args x V r j y) ≐
      cell (rightMap V (combination X T G d x y) d d d) r j := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hr hj).eqSymm)
  unfold scalarDot
  ipra_qsum_congr [hk] with [hj] using [subst_scalarData,subst_combination,subst_args]
  refine Prf.eqTrans ?_ ((scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (combination_at X T _ _ _ _ _ _ hk hj))).eqSymm
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] using [subst_cell,subst_args]
  refine (sweep_at X T _ _ _ _ _ _ _).eqTrans ((GaussianRationalPowerAlgebra.commute_nested _ _ _).eqTrans ?_)
  exact qmul_congr (.eqRefl _) ((mixed_at X (entries T) _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (SpreadClassPairing.entry_at T _ _ _ _))).eqSymm

#print axioms sweep_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
