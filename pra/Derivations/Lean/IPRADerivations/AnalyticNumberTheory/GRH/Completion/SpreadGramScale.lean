import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramRelation

/-! Scale the error estimate by an arbitrary natural h. A Gram
matrix C satisfying C + (h+h)D = b I loses at most (h+h)d units
of trace against a rank-k orthogonal projector. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_add natural_point_mul)
open GaussianPositiveRealArithmetic (positive subst_positive positive_congr positive_multiply positive_natural)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem double (h u v : PTm n) :
    Γ ⊢[PRAAx] qmul h (qsub (qadd u u) (qadd v v)) ≐
      qsub (qmul (qadd h h) u) (qmul (qadd h h) v) := by
  ipra_gauss_eq

theorem twice (h d t : PTm n)
    (e : Γ ⊢[PRAAx] positive (qsub (qadd (naturalPoint d) (naturalPoint d)) (qadd t t))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*(h+h))) (qmul (naturalPoint (h+h)) t)) := by
  have q := positive_congr (double (naturalPoint h) _ _)
    (positive_multiply _ _ (positive_natural h) e)
  have scale := natural_point_add (Γ := Γ) h h
  have prod := natural_point_mul (Γ := Γ) (h+h) d
  have swap : Γ ⊢[PRAAx] naturalPoint ((h+h)*d) ≐ naturalPoint (d*(h+h)) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [mul_comm _ _]
  ipra_rw [scale,prod,swap] at q using [subst_positive,subst_qsub,subst_qmul]
  exact q

private theorem rearrange (x y w : PTm n) :
    Γ ⊢[PRAAx] qsub w y ≐ qsub x (qsub (qadd x y) w) := by
  ipra_gauss_eq

theorem loss (x y z w : PTm n) (e : Γ ⊢[PRAAx] qadd x y ≐ z)
    (p : Γ ⊢[PRAAx] positive (qsub w y)) :
    Γ ⊢[PRAAx] positive (qsub x (qsub z w)) := by
  have h := positive_congr (rearrange x y w) p
  ipra_rw [e] at h using [subst_positive,subst_qsub]
  exact h

theorem scaled (b h d k x t u : PTm n)
    (e : Γ ⊢[PRAAx] relation (naturalPoint b) (naturalPoint (h+h)) x t u)
    (eq : Γ ⊢[PRAAx] u ≐ naturalPoint k)
    (p : Γ ⊢[PRAAx] positive (qsub (qadd (naturalPoint d) (naturalPoint d)) (qadd t t))) :
    Γ ⊢[PRAAx] positive (qsub x (qsub (naturalPoint (b*k)) (naturalPoint (d*(h+h))))) := by
  unfold relation at e
  exact loss _ _ _ _ (e.eqTrans ((qmul_congr (.eqRefl _) eq).eqTrans (natural_point_mul _ _)))
    (twice h d t p)

#print axioms scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
