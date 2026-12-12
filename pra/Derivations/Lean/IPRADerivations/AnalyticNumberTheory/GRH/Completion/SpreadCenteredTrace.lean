import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCenteredTable

/-! Compare the Gram matrix of a discarded component with a
Hermitian reference table. The trace splitting and symmetry of the
error are consequences of the matrix programs. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul canonical)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianPositiveRealArithmetic (positive subst_positive)
open SpreadMatrixTrace (same subst_same tr subst_tr diagonal_at)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadMatrixCompression (energy subst_energy column_star)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem centered_trace (A B d t : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] qadd (tr B d) (qmul (naturalPoint t) (tr (centered A B d t) d)) ≐ tr A d := by
  have clean : Γ ⊢[PRAAx] qmul qone (tr A d) ≐ tr A d := by
    have h : Γ ⊢[PRAAx] canonical (tr A d) := sum_canonical _ _ _
    ipra_gauss_eq with [h]
  refine Prf.eqTrans ?_ clean
  unfold tr
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [ht] using [subst_centered,subst_qone,subst_naturalPoint]
  simp only [diagonal_at]
  exact centered_relation _ _ _ _ _ ht hi

def approximation (X B M d w h : PTm n) :=
  let D := centered (gram X M d) B d (h+h)
  le one (h+h) ⋏ same (adjoint B d d) B d d ⋏
    positive (qsub (naturalPoint (d*w)) (tr B d)) ⋏
    positive (qsub (naturalPoint d) (energy D d d))

ipra_subst approximation

theorem trace_of_approximation (X B M d w h : PTm n)
    (a : Γ ⊢[PRAAx] approximation X B M d w h) :
    Γ ⊢[PRAAx] traceTest (tr B d) (centered (gram X M d) B d (h+h)) d w h (energy X M d) := by
  dsimp only [approximation] at a
  ipra_rcases a as ⟨ht,hs,main,small⟩
  exact .andI (centered_trace _ _ _ _ ht) (.andI main
    (.andI (centered_star _ _ _ _ ht (column_star _ _ _) hs) small))

#print axioms trace_of_approximation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
