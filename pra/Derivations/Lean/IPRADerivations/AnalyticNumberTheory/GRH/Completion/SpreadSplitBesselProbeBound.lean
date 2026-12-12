import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingCaps

/-! Charge just the scalar observation of the projected remainder.
The relative size L trades a larger test matrix against a smaller
remainder. Neither table has to be an isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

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
open SpreadProjectionPairing (gap)
open SpreadPairingSchwarz (weighted_difference gap_congr)
open SpreadPairingPositive (pairing_conj)
open SpreadPairingCaps (cancel_natural)
open SpreadClassMass (price)
open SpreadGramError (projection_saving)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted_price (L K A x y z : PTm n) :
    let t := naturalPoint one
    let s := naturalPoint (L*K)
    Γ ⊢[PRAAx] qadd (gap (qmul (qmul (point t) t) x)
        (qmul (qmul (point t) s) z) (qmul (qmul (point s) t) (point z))
        (qmul (qmul (point s) s) y))
      (qadd (qsub (naturalPoint (L*A)) x)
        (qmul (naturalPoint L) (qsub (naturalPoint A) (qmul (naturalPoint (L*K*K)) y)))) ≐
      qmul (naturalPoint L) (qsub (naturalPoint (two*A)) (symmetrize K z)) := by
  unfold gap symmetrize
  dsimp only
  unfold naturalPoint
  ipra_gauss_eq

theorem probe_bound (V F N l L K A : PTm n) (hl : Γ ⊢[PRAAx] le one L)
    (hv : Γ ⊢[PRAAx] positive (qsub (naturalPoint (L*A)) (massSq V N l)))
    (hf : Γ ⊢[PRAAx] price A (L*K*K) (massSq F N l)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (two*A))
      (symmetrize K (SpreadProjectionPairing.pairing V F N l))) := by
  have e := weighted_difference (Γ := Γ) (naturalPoint one) (naturalPoint (L*K)) V F N l
  have g := positive_congr (gap_congr (.eqRefl _) (.eqRefl _)
    (qmul_congr (.eqRefl _) (pairing_conj V F N l).eqSymm) (.eqRefl _)) e
  exact cancel_natural _ _ _ hl (positive_congr (weighted_price L K A _ _ _)
    (positive_add _ _ g (positive_add _ _ hv (positive_multiply _ _ (positive_natural L) hf))))

theorem probe_projected (V F Q N l L K A : PTm n) (hl : Γ ⊢[PRAAx] le one L)
    (hq : Γ ⊢[PRAAx] orthogonal Q N)
    (hv : Γ ⊢[PRAAx] positive (qsub (naturalPoint (L*A)) (massSq V N l)))
    (hf : Γ ⊢[PRAAx] price A (L*K*K) (massSq F N l)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (two*A))
      (symmetrize K (SpreadProjectionPairing.pairing V (rightMap Q F N N l) N l))) :=
  probe_bound _ _ _ _ _ _ _ hl hv (price_drop _ _ _ _ hf (projection_saving _ _ _ _ hq))

#print axioms probe_bound
#print axioms probe_projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
