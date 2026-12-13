import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkSubstitution

/-! Specialize a homogeneous part to radix powers. Source and target
programs then represent finite series on the same range of target words. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalMonicReconstruction (spike_miss)
open MinorSubst (digitTotal powerVector subst_powerVector linearApply linearInRange
  power_monomial digit_word seriesEntry seriesValue series_entry_at bufferBody image_series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem part_series_term (F : PTm 2) (x d U z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) :
    Γ ⊢[PRAAx] inst2 (partBody F) i (pairT (powerVector (succ d) z U) (partData x d U)) ≐
      inst2 (seriesEntry (homogeneousBody F)) i (pairT (partData x d U) z) := by
  refine (part_at F _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ ((series_entry_at _ _ _ _).eqTrans
    (qmul_congr (homogeneous_at F _ _ _ _) (.eqRefl _))).eqSymm
  ipra_cases (eq_or_ne (digitTotal (succ d) U i) d) as [ok,bad] with [hi]
  · exact qmul_congr (.eqRefl _) (power_monomial _ _ _ _ _ (digit_word _ _ _ hi ok))
  · exact (qmul_congr (spike_miss _ _ _ bad) (.eqRefl _)).eqTrans
      ((qmul_zero_left _).eqTrans
        ((qmul_congr (spike_miss _ _ _ bad) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm)

theorem part_series (F : PTm 2) (x d U z : PTm n) :
    let T := pw (succ d) U
    Γ ⊢[PRAAx] part F x d U T (powerVector (succ d) z U) ≐
      seriesValue (homogeneousBody F) T (partData x d U) z := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_partData,subst_powerVector,pw,subst_ap2]
  exact part_series_term F _ _ _ _ _ hi

theorem substituted_series (F : PTm 2) (x M m N U d J z : PTm n)
    (range : Γ ⊢[PRAAx] linearInRange M m N U) :
    let T := pw (succ d) U
    let P := image F x M m N d T J
    let w := linearApply M (powerVector (succ d) z U) m N
    Γ ⊢[PRAAx] seriesValue bufferBody T (pairT P (d*T)) z ≐ part F x d N J w :=
  (image_series _ _ _ _ _ _ _ _ _ range).eqSymm.eqTrans
    (image_value F _ _ _ _ _ _ _ _ range)

#print axioms part_series_term
#print axioms part_series
#print axioms substituted_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
