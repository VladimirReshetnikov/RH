import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselDilation

/-! Dividing the ordered residual by the square of 8b² gives
the original normalization. Multiplication by the coefficient
then gives the required scale-32 error with no rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadGramError (unitFraction centered quotient centered_at subst_centered)
open SpreadMatrixTrace (same)
open SpreadLevelScale (coefficient)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalization (b : PTm n) :
    Γ ⊢[PRAAx] accuracy b*accuracy b ≐ num 32*coefficient b := by
  unfold coefficient accuracy
  ipra_ring

private theorem recover (t k x y : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] qmul (naturalPoint k) (quotient (t*k) x y) ≐ quotient t x y := by
  have h := Common.one_le_mul _ _ ht hk
  unfold quotient unitFraction naturalPoint
  ipra_gauss_eq with [ht,hk,h]

theorem unscale (A B b d : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] same (dilate (centered A B d (accuracy b*accuracy b)) d (coefficient b))
      (centered A B d (num 32)) d d := by
  have hk : Γ ⊢[PRAAx] le one (coefficient b) := by
    have h := Common.one_le_mul _ _ hb hb
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ one) h) h
  ipra_rw [normalization b] using [SpreadMatrixTrace.subst_same,subst_dilate,subst_centered]
  unfold same
  ipra_enter [hi] with [hk] using [subst_dilate,subst_centered,coefficient]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi,hk] using [subst_dilate,subst_centered]
  exact (dilate_at _ _ _ _ _ hi hj).eqTrans
    ((qmul_congr (.eqRefl _) (centered_at _ _ _ _ _ _ hi hj)).eqTrans
    ((recover _ _ _ _ (by ipra_le!) hk).eqTrans (centered_at _ _ _ _ _ _ hi hj).eqSymm))

#print axioms normalization
#print axioms unscale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
