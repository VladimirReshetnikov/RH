import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeBound

/-! Combine the reference bound, scalar comparison and observation
cost before dividing by the number of translates. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem collect_price (A K r s z : PTm n) :
    let u := qsub s r
    let v := qadd (qmul (naturalPoint A) s) (qmul (naturalPoint K) z)
    Γ ⊢[PRAAx] qadd (qsub (naturalPoint (A*num 64)) (symmetrize (num 16*A) r))
      (qadd (qmul (naturalPoint (num 16*A)) (qsub (naturalPoint two) (qadd u (point u))))
        (qmul (naturalPoint (num 16)) (qsub (naturalPoint (two*A)) (symmetrize K z)))) ≐
      qsub (naturalPoint (A*num 128)) (symmetrize (num 16) v) := by
  dsimp only
  unfold symmetrize naturalPoint
  ipra_gauss_eq

theorem probe_cost (A K r s z : PTm n)
    (ref : Γ ⊢[PRAAx] positive (qsub (naturalPoint (A*num 64)) (symmetrize (num 16*A) r)))
    (hs : Γ ⊢[PRAAx] excess s r)
    (hz : Γ ⊢[PRAAx] positive (qsub (naturalPoint (two*A)) (symmetrize K z))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (A*num 128))
      (symmetrize (num 16) (qadd (qmul (naturalPoint A) s) (qmul (naturalPoint K) z)))) :=
  positive_congr (collect_price A K r s z) (positive_add _ _ ref (positive_add _ _
    (positive_multiply _ _ (positive_natural _) hs) (positive_multiply _ _ (positive_natural _) hz)))

private theorem real_scale (J x t : PTm n)
    (real : Γ ⊢[PRAAx] point x ≐ x) (eq : Γ ⊢[PRAAx] x ≐ qmul (naturalPoint (num 32)) t) :
    Γ ⊢[PRAAx] symmetrize (num 16) (qmul (naturalPoint J) t) ≐ qmul (naturalPoint J) x := by
  have e := qadd_congr eq.eqSymm ((point_congr eq.eqSymm).eqTrans real)
  unfold symmetrize
  refine Prf.eqTrans ?_ ((qmul_congr (.eqRefl (SpreadGramError.unitFraction two))
    (qmul_congr (.eqRefl (naturalPoint J)) e)).eqTrans ?_) <;>
    unfold SpreadGramError.unitFraction naturalPoint <;> ipra_gauss_eq

theorem probe_share (J d K r s z t x : PTm n)
    (hj : Γ ⊢[PRAAx] le one J)
    (ref : Γ ⊢[PRAAx] positive (qsub (naturalPoint (J*d*num 64)) (symmetrize (num 16*(J*d)) r)))
    (hs : Γ ⊢[PRAAx] excess s r)
    (hz : Γ ⊢[PRAAx] positive (qsub (naturalPoint (two*(J*d))) (symmetrize K z)))
    (e : Γ ⊢[PRAAx] qmul (naturalPoint J) t ≐
      qadd (qmul (naturalPoint (J*d)) s) (qmul (naturalPoint K) z))
    (real : Γ ⊢[PRAAx] point x ≐ x) (eq : Γ ⊢[PRAAx] x ≐ qmul (naturalPoint (num 32)) t) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*num 128)) x) := by
  have a := probe_cost _ _ _ _ _ ref hs hz
  have b := (qmul_congr (.eqRefl (naturalPoint (num 16)))
    (qadd_congr e.eqSymm (point_congr e.eqSymm))).eqTrans (real_scale J x t real eq)
  apply SpreadPairingCaps.cancel_natural _ _ _ hj
  refine positive_congr ((qsub_congr (.eqRefl _) b).eqTrans ?_) a
  unfold naturalPoint
  ipra_gauss_eq

#print axioms probe_cost
#print axioms probe_share

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
