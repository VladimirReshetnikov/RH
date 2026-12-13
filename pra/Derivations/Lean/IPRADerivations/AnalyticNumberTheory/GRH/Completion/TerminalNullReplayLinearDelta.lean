import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearIncidence

/-! Collapse a row of the incidence matrix to its one addressed Kronecker power. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem delta_at (h j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB power) j (pairT h y) ≐ eqb h j * inst2 power j y := by
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair] using [subst_eqb,subst_inst2]

theorem evaluated_row (Q b m i R l d z a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] inst2 (oB evaluated) a
      (pairT (volume Q b m) (pairT (data b m i R l) (pairT d z))) ≐
      cell R a l * pw z (pw (succ d) (linearIndex b m i a)) := by
  have bound := linear_index_lt _ _ _ _ _ hi ha
  have e := (sum_delta power (x := pairT d z) bound).eqTrans (power_at d z _)
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (congrMul (.eqRefl _) e))
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_linearIndex,subst_cell,subst_data]
  ipra_rw [read_row,evaluated_at,selected_at,delta_at]
  ipra_ring

theorem evaluated_column (m x y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB evaluated) j (pairT m (pairT x y)) ≐
      inst2 power j y * inst2 (pB selected) j (pairT m x) := by
  ipra_rw [pB_at,pB_at]
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_ha]
  ipra_rw [VectorGrid.read_column,evaluated_at,VectorGrid.read_column]
  ipra_ring

#print axioms delta_at
#print axioms evaluated_row
#print axioms evaluated_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
