import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionNumerator

/-! The integer projector window is the real trace of Y* P Y
at scale R² D. Here R clears the translate and D clears the
projector for the current selection history. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadGramEntries (Coordinates)
open SpreadMatrixTrace (diagonal_at)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadProjectorGram (Projector parameter subst_parameter columns inputs subst_inputs
  segment segment_at window)
open SpreadProjectionPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (P : Projector) (X : Coordinates) (E Y L N g d x D R : PTm n)
  (hP : Γ ⊢[PRAAx] SpreadProjectorSize.clears P E L N x D)
  (hX : Γ ⊢[PRAAx] SpreadTranslatedTable.clears X Y L d g x R)
  (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] le one R)

include hP hX hL hD hR

theorem diagonal (j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] reads (cell (rightMap (adjoint Y L d) (rightMap E Y L L d) d L d) j j)
      ((columns P X).val (g*d+j) (inputs L N x)) (R*(R*D)) := by
  refine change_read (flatten E Y L d j hL hj) (work_sum P X L N _ x)
    (accumulate _ _ _ _ _ _ (Common.one_le_mul _ _ hR (Common.one_le_mul _ _ hR hD)) ?_)
  ipra_enter [hu] with [hP,hX,hL,hD,hR,hj] using [subst_data,subst_parameter,
    SpreadProjectorSize.subst_clears,SpreadTranslatedTable.subst_clears]
  exact numerator P X _ _ _ _ _ _ _ _ _ _ _ hP hX hL hD hR hj hu

theorem projected :
    Γ ⊢[PRAAx] reads (pairing Y (rightMap E Y L L d) L d)
      (window P X L N g d x) (R*(R*D)) := by
  unfold pairing SpreadMatrixTrace.tr window
  refine accumulate _ _ _ _ _ _ (Common.one_le_mul _ _ hR (Common.one_le_mul _ _ hR hD)) ?_
  ipra_enter [hj] with [hP,hX,hL,hD,hR] using [subst_inputs,subst_rightMap,subst_adjoint,
    SpreadProjectorSize.subst_clears,SpreadTranslatedTable.subst_clears]
  rw [diagonal_at]
  exact change_read (.eqRefl _) (segment_at _ _ _ _ _).symm
    (diagonal P X _ _ _ _ _ _ _ _ _ hP hX hL hD hR _ hj)

#print axioms projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace
