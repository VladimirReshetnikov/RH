import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeRemainder

/-! For the cost of a discarded level only the trace of the
Hermitian model is needed. Its value on the corrected family
costs 64d. Allow a further 32d for a one-sided trace change. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient Level)
open SpreadClassPairing (character hermitian_star model_trace)
open SpreadGramError (approximation sub_congr centered subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint natural_point_add subst_naturalPoint)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_congr subst_positive)
open SpreadMatrixCompression (energy subst_energy)
open SpreadOrthogonalProjector (gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_trace (L : Level n) (b d : PTm n) (h : Γ ⊢[PRAAx] L.tests b d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*num 64)) (tr (L.principal b d) d)) := by
  dsimp only [Level.tests] at h
  ipra_rcases h as ⟨g,k,p,c,x,y⟩
  have paid := SpreadClassPairing.principal (character L.matrices) L.perm L.inv L.size L.group
    (coefficient b) L.projection (pairT d L.input) two two (num 16*d) d (num 64)
    g k p c x y (SpreadLevelScale.dimension_price _)
  exact positive_congr (sub_congr (.eqRefl _) (model_trace _ _ _ _ _ _ _).eqSymm) paid

def traceCost (A B d : PTm n) :=
  positive (qsub (naturalPoint (d*num 32)) (qsub (tr A d) (tr B d)))

ipra_subst traceCost

private theorem telescope (a b x y : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub a y) (qsub b (qsub x y)) ≐ qsub (qadd a b) x := by
  ipra_gauss_eq

theorem trace_cost (L : Level n) (b d A : PTm n)
    (h : Γ ⊢[PRAAx] L.tests b d) (e : Γ ⊢[PRAAx] traceCost A (L.principal b d) d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*num 96)) (tr A d)) := by
  have a := level_trace L b d h
  have u := positive_congr (telescope _ _ _ _) (positive_add _ _ a e)
  have eq : Γ ⊢[PRAAx] d*num 64+d*num 32 ≐ d*num 96 := by ipra_ring
  ipra_rw [natural_point_add,eq] at u using [subst_positive,subst_qsub,subst_naturalPoint]
  exact u

#print axioms level_trace
#print axioms trace_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
