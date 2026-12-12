import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeMatrix

/-! Subtract a single observation of the remainder from the trace
of each original amplitude. Normalize by the number of translates
and the column dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_congr
  positive_natural subst_positive)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadMatrixTrace (same subst_same read chain pre post flip tr subst_tr trace_eq)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadClassPairing (combination subst_combination character character_at coeff symmetrize)
open SpreadGramError (inner subst_inner)
open SpreadLevelScale (coefficient share)
open SpreadGramError (quotient subst_quotient unitFraction mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signalData (J d x z : PTm n) := pairT (pairT J d) (pairT x z)

def signal (H C : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  quotient (fstT a*sndT a)
    (qmul (naturalPoint (fstT a)) (inst2 H (var 0) (fstT b)))
    (inst2 C (var 0) (sndT b))

ipra_subst signalData

theorem signal_at (H C : PTm 2) (J d x z g : PTm n) :
    Γ ⊢[PRAAx] inst2 (signal H C) g (signalData J d x z) ≐
      quotient (J*d) (qmul (naturalPoint J) (inst2 H g x)) (inst2 C g z) := by
  change Γ ⊢[PRAAx] Syn.subst ![g,signalData J d x z] (signal H C) ≐ _
  simp only [signal,signalData,subst_quotient,subst_qmul,subst_naturalPoint,subst_inst2,subst_fstT,
    subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT J d) (pairT x z)
  have b := snd_pair (Γ := Γ) (pairT J d) (pairT x z)
  ipra_congr (quotient (var 0*var 1) (qmul (naturalPoint (var 0)) (var 2)) (var 3) : PTm 4)
    with [a.fstE,a.sndE,congrInst2 H (Prf.eqRefl g) b.fstE,congrInst2 C (Prf.eqRefl g) b.sndE]

private theorem separate_signal (J d K c h u : PTm n) (hd : Γ ⊢[PRAAx] le one (J*d)) :
    let t := qmul (naturalPoint K) c
    Γ ⊢[PRAAx] qmul (naturalPoint J) (qmul t h) ≐
      qadd (qmul (naturalPoint (J*d)) (qmul t (quotient (J*d) (qmul (naturalPoint J) h) u)))
        (qmul (naturalPoint K) (qmul c u)) := by
  unfold quotient unitFraction
  dsimp only
  unfold naturalPoint
  ipra_gauss_eq with [hd]

theorem signal_sum (H C : PTm 2) (J d G K P x z : PTm n)
    (hd : Γ ⊢[PRAAx] le one (J*d)) :
    Γ ⊢[PRAAx] qmul (naturalPoint J) (pairing H G K P x) ≐
      qadd (qmul (naturalPoint (J*d)) (pairing (signal H C) G K P (signalData J d x z)))
        (qmul (naturalPoint K) (SpreadGramError.inner firstRow C G P z)) := by
  unfold pairing SpreadGramError.inner
  ipra_qsum_congr [hg] with [hd] using [subst_signalData,subst_naturalPoint]
  refine (qmul_congr (.eqRefl _) ((mixed_at coeff H _ _ _).eqTrans
    (qmul_congr (scaled_first _ _ _) (.eqRefl _)))).eqTrans (Prf.eqTrans ?_
    (qadd_congr (qmul_congr (.eqRefl _) ((mixed_at coeff (signal H C) _ _ _).eqTrans
      (qmul_congr (scaled_first _ _ _) (signal_at _ _ _ _ _ _ _))))
      (qmul_congr (.eqRefl _) (mixed_at firstRow C _ _ _))).eqSymm)
  exact separate_signal _ _ _ _ _ _ hd

#print axioms signal_at
#print axioms signal_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
