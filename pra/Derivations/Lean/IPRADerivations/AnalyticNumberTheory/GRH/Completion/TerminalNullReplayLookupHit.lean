import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLookupSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftDirection

/-! Read the padded source matrix at any address. The matching site and row recover a direction cell. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex slotSite address subst_address subst_slotSite subst_slotRow
  source_address_injective linear_bounds address_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_address (Q b m F L i s r a l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hs : Γ ⊢[PRAAx] lt s Q)
    (hr : Γ ⊢[PRAAx] lt r b) (ha : Γ ⊢[PRAAx] lt a m) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (cell (matrix Q b m F L) i (address b m s r a)) l ≐
      eqb (slotSite b i) s * eqb (MinorSubst.slotRow b i) r * cell (entry L i) a l := by
  have hb := (linear_bounds _ _ _ hi).andE₂
  have hj := address_lt _ _ _ _ _ _ hs hr ha
  refine (matrix_at _ _ _ _ _ _ _ _ hi hj hl).eqTrans ((pB_at _ _ _ _).eqTrans ?_)
  apply sum_point _ _ _ _ _ ha
  ipra_enter [ht] with [hb,hr,ha] using [subst_address,subst_data,subst_eqb,subst_slotSite,
    subst_slotRow,subst_cell,subst_entry]
  exact (VectorGrid.read_column _ _ _ _).eqTrans (selected_source _ _ _ _ _ _ _ _ _ hb hr ha ht)

theorem matrix_hit (Q b m F L i a l : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (ha : Γ ⊢[PRAAx] lt a m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (cell (matrix Q b m F L) i (linearIndex b m i a)) l ≐
      cell (entry L i) a l := by
  have h := linear_bounds _ _ _ hi
  refine (matrix_address _ _ _ _ _ _ _ _ _ _ hi h.andE₁ h.andE₂ ha hl).eqTrans ?_
  ipra_rw [eqb_of_eq (Prf.eqRefl (slotSite b i)),eqb_of_eq (Prf.eqRefl (MinorSubst.slotRow b i)),
    one_mul,one_mul]

#print axioms matrix_address
#print axioms matrix_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
