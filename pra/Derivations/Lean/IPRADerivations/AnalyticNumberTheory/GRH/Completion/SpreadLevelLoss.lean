import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTraceBound

/-! Pay the two-prime loss in the original moment tests. Each
factor uses its own principal trace and error allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open SpreadMatrixTrace (same subst_same tr subst_tr)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram)
open SpreadMatrixCompression (energy subst_energy)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceTest (B D d w h z : PTm n) :=
  (qadd B (qmul (naturalPoint (h+h)) (tr D d)) ≐ z) ⋏
    positive (qsub (naturalPoint (d*w)) B) ⋏ same (adjoint D d d) D d d ⋏
    positive (qsub (naturalPoint d) (energy D d d))

ipra_subst traceTest

private theorem combine (x y z : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub x y) (qsub y z) ≐ qsub x z := by
  ipra_gauss_eq

theorem separate {B D d w h z : PTm n} (a : Γ ⊢[PRAAx] traceTest B D d w h z) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*(w+(h+h)))) z) := by
  unfold traceTest at a
  ipra_rcases a as ⟨e,main,hs,small⟩
  exact single_loss _ _ _ _ _ _ e main hs small

theorem two_levels (P Q R Y L M d B C D E u v h k : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q M)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (both : Γ ⊢[PRAAx] same (gram R L M) (rightMap P Q M M M) M M)
    (a : Γ ⊢[PRAAx] traceTest B D d u h (energy (removed P Y M d) M d))
    (b : Γ ⊢[PRAAx] traceTest C E d v k (energy (removed Q Y M d) M d)) :
    Γ ⊢[PRAAx] positive
      (qsub (naturalPoint (d*((u+(h+h))+(v+(k+k))))) (energy (lost R Y L M d) M d)) := by
  have total := cost_sum _ _ _ (separate a) (separate b) (.eqRefl _)
  exact positive_congr (combine _ _ _) (positive_add _ _ total (joint_loss P Q R Y L M d hp hq hr both))

#print axioms two_levels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
