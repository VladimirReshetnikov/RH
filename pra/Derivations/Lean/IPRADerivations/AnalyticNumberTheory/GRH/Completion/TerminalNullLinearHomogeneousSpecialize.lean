import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousSubstitution

/-! On the ordinary power vector, the degree selection becomes a
univariate power series of the retained coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qmul_zero_left)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open RationalGaussianEmbedding (embed subst_embed)
open GaussianRationalPowerAlgebra (qmul_commutative)
open MonomialValue (monomial subst_monomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_series_hit (W A B h d U z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) :
    Γ ⊢[PRAAx] inst2 orderPartBody i (pairT (powerVector (succ d) z U) (selectedData W A B h d U)) ≐
      inst2 (seriesEntry selectedBody) i (pairT (selectedData W A B h d U) z) := by
  refine (order_part_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ ((series_entry_at _ _ _ _).eqTrans
    (qmul_congr (selected_body_at _ _ _ _ _ _ _) (.eqRefl _))).eqSymm
  ipra_cases (eq_or_ne (digitTotal (succ d) U i) d) as [ok,bad] with [hi]
  · exact qmul_congr (.eqRefl _) (power_monomial _ _ _ _ _ (digit_word _ _ _ hi ok))
  · exact (qmul_congr (spike_miss _ _ _ bad) (.eqRefl _)).eqTrans
      ((qmul_zero_left _).eqTrans
        ((qmul_congr (spike_miss _ _ _ bad) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm)

theorem order_part_series (W A B h d U z : PTm n) :
    let H := pw (succ d) U
    Γ ⊢[PRAAx] orderPart W A B h d U H (powerVector (succ d) z U) ≐
      seriesValue selectedBody H (selectedData W A B h d U) z := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_selectedData,subst_powerVector,pw,subst_ap2]
  exact selected_series_hit _ _ _ _ _ _ _ _ hi

theorem order_image_series (M m N U W A B h d J z : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U) :
    let T := pw (succ d) U
    let P := orderImage M m N d T W A B h J
    let w := linearApply M (powerVector (succ d) z U) m N
    Γ ⊢[PRAAx] seriesValue bufferBody T (pairT P (d*T)) z ≐ orderPart W A B h d N J w :=
  (image_series _ _ _ _ _ _ _ _ _ range).eqSymm.eqTrans
    (order_image_value _ _ _ _ _ _ _ _ _ _ _ range)

#print axioms selected_series_hit
#print axioms order_part_series
#print axioms order_image_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
