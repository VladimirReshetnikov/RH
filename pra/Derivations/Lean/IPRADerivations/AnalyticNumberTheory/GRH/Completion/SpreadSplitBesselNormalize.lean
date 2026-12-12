import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselDifference

/-! Convert the raw error calculation to the ordered residual.
Both the Gram matrix and the principal term contain exactly
the square of the amplitude denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 244000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr point_mul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at coeff coeff_at)
open SpreadGramError (mixed_at real_natural centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read)
open SpreadLevelScale (coefficient)
open SpreadRamifiedBudget (accuracy)
open SpreadOrthogonalProjector (gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cancel_scale (t x y : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] quotient t (qmul (naturalPoint t) x) (qmul (naturalPoint t) y) ≐ qsub x y := by
  unfold quotient unitFraction naturalPoint
  ipra_gauss_eq with [ht]

theorem principal_factor (b d y : PTm n) :
    let c := num 16*d
    Γ ⊢[PRAAx] qmul (naturalPoint (c+c)) (qmul (naturalPoint (coefficient b)) y) ≐
      qmul (naturalPoint (accuracy b*accuracy b)) (qmul (naturalPoint d) y) := by
  intro c
  have e : Γ ⊢[PRAAx] (c+c)*coefficient b ≐ accuracy b*accuracy b*d := by
    ipra_rw [normalization b]
    unfold c
    ipra_ring
  have f : Γ ⊢[PRAAx] naturalPoint ((c+c)*coefficient b) ≐ naturalPoint (accuracy b*accuracy b*d) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [e]
  open GaussianReciprocalHorner GaussianRationalNaturalScale in
    exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr
      ((natural_point_mul _ _).eqTrans (f.eqTrans (natural_point_mul _ _).eqSymm)) (.eqRefl _)).eqTrans
        (qmul_associative _ _ _))

def compressed (A : PTm 2) (G P b d a M X : PTm n) :=
  same (gram X M d) (dilate (combination firstRow A G d P a) d (accuracy b*accuracy b)) d d

ipra_subst compressed [accuracy]
ipra_subst ordered [accuracy,coefficient]

theorem identify_at (A U T : PTm 2) (G P b d a z y M X i j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] errors A U T G d a z y) (ha : Γ ⊢[PRAAx] compressed A G P b d a M X) :
    Γ ⊢[PRAAx] cell (combination firstRow T G d P y) i j ≐
      cell (ordered U G b P z d M X) i j := by
  have hl : Γ ⊢[PRAAx] le one (accuracy b) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) hb) hb
  have left := (read ha hi hj).eqTrans (dilate_at _ _ _ _ _ hi hj)
  let c := num 16*d
  have right := (dilate_at (combination coeff U G d (pairT (coefficient b) P) z) d
    (c+c) i j hi hj).eqTrans ((qmul_congr (.eqRefl _) (scale_first U _ _ _ _ _ _ _ hi hj)).eqTrans
      (principal_factor b d _))
  exact (weighted_error A U T _ _ _ _ _ _ _ _ hi hj h).eqTrans
    ((centered_at _ _ _ _ _ _ hi hj).eqTrans
      ((qmul_congr (.eqRefl _) (sub_congr left right)).eqTrans
        (cancel_scale _ _ _ (Common.one_le_mul _ _ hl hl)))).eqSymm

#print axioms principal_factor
#print axioms identify_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
