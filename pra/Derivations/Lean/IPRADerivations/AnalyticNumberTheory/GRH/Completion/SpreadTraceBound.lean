import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTraceUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadJointLoss

/-! Price a trace by its principal contribution and the total
squared energy of a normalized Hermitian remainder. The factor
two avoids rounding when clearing the error allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_add)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add)
open SpreadMatrixTrace (same trace_eq tr)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixCompression (energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_bound (D d h : PTm n)
    (hs : Γ ⊢[PRAAx] same (adjoint D d d) D d d)
    (small : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy D d d))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*(h+h))) (qmul (naturalPoint (h+h)) (tr D d))) := by
  have star := unit_star (Γ := Γ) d
  have orth : Γ ⊢[PRAAx] orthogonal (unitTable d) d :=
    .andI star (unit_right _ _ star)
  have e := bound D _ d d hs small orth (unit_dimension d) (le_refl _)
  have diag := trace_eq (unit_right _ _ hs)
  exact twice h d _ (positive_congr (sub_congr (.eqRefl _) (qadd_congr diag diag)) e)

private theorem collect (a b x y : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub a x) (qsub b y) ≐ qsub (qadd a b) (qadd x y) := by
  ipra_gauss_eq

theorem cost_sum {x y z : PTm n} (d a b : PTm n)
    (hx : Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*a)) x))
    (hy : Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*b)) y))
    (hz : Γ ⊢[PRAAx] qadd x y ≐ z) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*(a+b))) z) := by
  have prod : Γ ⊢[PRAAx] naturalPoint (d*a+d*b) ≐ naturalPoint (d*(a+b)) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [by ipra_ring]
  exact positive_congr ((collect _ _ _ _).eqTrans
    (sub_congr ((natural_point_add _ _).eqTrans prod) hz)) (positive_add _ _ hx hy)

theorem single_loss (B D d w h z : PTm n)
    (trace : Γ ⊢[PRAAx] qadd B (qmul (naturalPoint (h+h)) (tr D d)) ≐ z)
    (main : Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*w)) B))
    (hs : Γ ⊢[PRAAx] same (adjoint D d d) D d d)
    (small : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy D d d))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*(w+(h+h)))) z) :=
  cost_sum _ _ _ main (trace_bound _ _ _ hs small) trace

#print axioms single_loss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
