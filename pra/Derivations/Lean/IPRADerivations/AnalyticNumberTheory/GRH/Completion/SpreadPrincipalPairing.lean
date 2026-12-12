import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCenteredTrace

/-! The principal trace at a single prime is a pairing of projection
coefficients with averaged characters. After scaling the two tables to
comparable energies, use their squared difference to bound the sum of
both orientations. This avoids square roots and division by norms. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_multiply positive_natural)
open SpreadProjectionPairing (pairing gap difference)
open SpreadMatrixCompression (energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cancel_gap (v a b x y : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub v (qadd a b)) (gap a x y b) ≐ qsub v (qadd x y) := by
  unfold gap
  ipra_gauss_eq

theorem symmetric_bound (X Y M N a b : PTm n)
    (hx : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (energy X M N)))
    (hy : Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (energy Y M N))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (a+b)) (qadd (pairing X Y M N) (pairing Y X M N))) := by
  have merge : Γ ⊢[PRAAx] positive (qsub (naturalPoint (a+b))
      (qadd (energy X M N) (energy Y M N))) := by
    have h : Γ ⊢[PRAAx] qadd (qsub (naturalPoint a) (energy X M N))
        (qsub (naturalPoint b) (energy Y M N)) ≐
        qsub (naturalPoint (a+b)) (qadd (energy X M N) (energy Y M N)) := by
      refine Prf.eqTrans ?_ (sub_congr (GaussianRationalNaturalScale.natural_point_add _ _) (.eqRefl _))
      ipra_gauss_eq
    exact positive_congr h (positive_add _ _ hx hy)
  exact positive_congr (cancel_gap _ _ _ _ _) (positive_add _ _ merge (difference X Y M N))

private theorem scale_gap (s a x : PTm n) :
    Γ ⊢[PRAAx] qmul s (qsub a x) ≐ qsub (qmul s a) (qmul s x) := by
  ipra_gauss_eq

theorem principal (X Y M N a b d w c z : PTm n)
    (hx : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (energy X M N)))
    (hy : Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (energy Y M N)))
    (fit : Γ ⊢[PRAAx] le (c*(a+b)) (d*w))
    (read : Γ ⊢[PRAAx] qmul (naturalPoint c) (qadd (pairing X Y M N) (pairing Y X M N)) ≐ z) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*w)) z) := by
  have low := positive_congr ((scale_gap _ _ _).eqTrans (sub_congr (natural_point_mul _ _) read))
    (positive_multiply _ _ (positive_natural c) (symmetric_bound _ _ _ _ _ _ hx hy))
  refine positive_congr ?_ (positive_add _ _ (natural_order _ _ fit) low)
  ipra_gauss_eq

#print axioms principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
