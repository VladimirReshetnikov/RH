import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarCycle

/-! Compute the character of the principal family directly
from the traces of the amplitude and the complementary terms.
No individual diagonal entries have to be identified. -/

set_option autoImplicit false
set_option maxHeartbeats 375000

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
open SpreadGramError (centered_trace centered)
open SpreadMatrixTrace (diagonal_at)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open GaussianRationalConjugationFiniteOperations (point_body_at point_sum)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjoint_trace (E d : PTm n) :
    Γ ⊢[PRAAx] tr (adjoint E d d) d ≐ point (tr E d) := by
  unfold tr
  refine Prf.eqTrans ?_ (point_sum _ _ _).eqSymm
  ipra_qsum_congr [hi] using [subst_adjoint]
  simp only [point_body_at,diagonal_at]
  exact adjoint_at _ _ _ _ _ hi hi

theorem remainder_trace (A E : PTm 2) (d a h i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let U := remainderModel A E
    let y := pairT d (rawData d a h)
    Γ ⊢[PRAAx] qsub (tr (inst2 A i a) d) (point (tr (inst2 E i h) d)) ≐
      qmul (naturalPoint d) (inst2 (character U) i y) := by
  intro U y
  let T := inst2 E i h
  let V := centered (inst2 A i a) (adjoint T d d) d d
  have e : Γ ⊢[PRAAx] inst2 (character U) i y ≐ tr V d := by
    refine (character_at _ _ _ _).eqTrans ?_
    ipra_rw [remainder_at] using [subst_tr]
  have g := centered_trace (inst2 A i a) (adjoint T d d) d d hd
  refine (sub_congr g.eqSymm (adjoint_trace T d).eqSymm).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) e).eqSymm)
  ipra_gauss_eq

#print axioms adjoint_trace
#print axioms remainder_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
