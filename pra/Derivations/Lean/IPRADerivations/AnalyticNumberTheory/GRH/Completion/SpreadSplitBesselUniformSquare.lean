import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTraceSquare

/-! Square and sum pointwise errors before comparing with the
projection. The sufficient precision now depends on the square
root of the number of group elements. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors field nonempty)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient)
open SpreadClassPairing (character character_at coeff hermitian_star model_trace symmetrize)
open SpreadGramError (inner subst_inner sub_congr subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_natural
  positive_congr subst_positive)
open SpreadMatrixCompression (subst_energy)
open SpreadGramError (mixed_at principal_of_lists)
open SpreadClassMass (pay price subst_price add_prices)
open GaussianRationalConjugation (point_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalHorner (qadd_canonical)
open GaussianRationalMetric (distanceBounded)
open SpreadGramError (mixedTerm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem per_entry (u v B W : PTm n) (hw : Γ ⊢[PRAAx] le one W)
    (e : Γ ⊢[PRAAx] distanceBounded u v B W) :
    Γ ⊢[PRAAx] price (num 4*B*B) (W*W) (square (qmul (naturalPoint two) (qsub u v))) := by
  have c := cost_of_radius (qsub u v) B W hw e
  refine positive_congr ?_ (positive_multiply _ _ (positive_natural (num 4)) c)
  unfold square naturalPoint
  ipra_gauss_eq

theorem uniform_square (Y V : PTm 2) (G B W y v : PTm n)
    (hw : Γ ⊢[PRAAx] le one W) (fit : Γ ⊢[PRAAx] le (two*G*B*B) (W*W))
    (h : Γ ⊢[PRAAx] closeMeans Y V G B W y v) :
    let T := doubleError Y V
    let t := pairT y v
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (SpreadGramError.inner T T G t t)) := by
  intro T t
  let C := num 4*B*B
  refine pay two (W*W) _ (ap2 (sumF (var 1 : PTm 2)) G C)
    (Common.one_le_mul _ _ hw hw) (sum_canonical _ _ _) ?_ ?_
  · refine add_prices (mixedTerm T T) (var 1) _ _ _ _ ?_
    unfold t T C
    ipra_enter [hi] with [hw] using [subst_price]
    ipra_rw [mixed_at,double_at] using [subst_price,subst_point,subst_qmul]
    exact per_entry _ _ _ _ hw (h.allOpen.wk.impE hi)
  · refine le_congr (sum_const_param G C).eqSymm (.eqRefl _) ?_
    unfold C
    ipra_le 2*sl fit

#print axioms uniform_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
