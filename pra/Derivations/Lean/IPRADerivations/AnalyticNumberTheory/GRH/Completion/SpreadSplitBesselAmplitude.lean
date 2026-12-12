import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselFamily

/-! Compute the translated columns and their amplitude matrices
from the representation table and a single rectangular frame. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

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

def frameData (H M d y : PTm n) := pairT (pairT M d) (pairT H y)

def moved (D : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let h := sndT (var 1)
  rightMap (inst2 D (var 0) (sndT h)) (fstT h) (fstT a) (fstT a) (sndT a)

def amplitude (D : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let M := fstT a
  let d := sndT a
  rightMap (adjoint (fstT (sndT (var 1))) M d) (moved D) d M d

ipra_subst frameData

theorem moved_at (D : PTm 2) (g H M d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (moved D) g (frameData H M d y) ≐ rightMap (inst2 D g y) H M M d := by
  change Γ ⊢[PRAAx] Syn.subst ![g,frameData H M d y] (moved D) ≐ _
  simp only [moved,frameData,subst_inst2,subst_rightMap,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT M d) (pairT H y)
  have b := snd_pair (Γ := Γ) (pairT M d) (pairT H y)
  ipra_congr (rightMap (var 0) (var 1) (var 2) (var 2) (var 3) : PTm 4)
    with [congrInst2 D (Prf.eqRefl g) b.sndE,b.fstE,a.fstE,a.sndE]

theorem amplitude_at (D : PTm 2) (g H M d y : PTm n) :
    let u := frameData H M d y
    Γ ⊢[PRAAx] inst2 (amplitude D) g u ≐
      rightMap (adjoint H M d) (inst2 (moved D) g u) d M d := by
  intro u
  change Γ ⊢[PRAAx] Syn.subst ![g,u] (amplitude D) ≐ _
  simp only [u,frameData,inst2,amplitude,subst_rightMap,subst_adjoint,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT M d) (pairT H y)
  have b := snd_pair (Γ := Γ) (pairT M d) (pairT H y)
  ipra_congr (rightMap (adjoint (var 0) (var 1) (var 2)) (var 3) (var 2) (var 1) (var 2) : PTm 4)
    with [b.fstE,a.fstE,a.sndE,Prf.eqRefl (Γ := Γ) (Syn.subst ![g,pairT (pairT M d) (pairT H y)] (moved D))]

#print axioms moved_at
#print axioms amplitude_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
