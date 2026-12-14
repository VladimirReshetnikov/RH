import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDecode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPowerBound

/-! The exponents in one coupling stay inside the label box. Each occurrence
in a powered product adds at most the width of that box. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coupled_series_bound (p F S H M d N Q b m T k : PTm n) :
    Γ ⊢[PRAAx] bounded (coupledSeries p F S H M d N Q b m T k) (pw (succ d) N) := by
  apply bound_of
  ipra_enter [hi] using [subst_coupledSeries,subst_count,subst_exponent,pw]
  ipra_scope i sh Δ shifting [p,F,S,H,M,d,N,Q,b,m,T,k]
  have size := lt_congr (.eqRefl _) (coupled_count p' F' S' H' M' d' N' Q' b' m' T' k') hi
  have h := address_split _ _ _ i size
  have label := h.andE₂.andE₂.andE₁
  have e := coupled_term p' F' S' H' M' d' N' Q' b' m' T' k' _ _ _ h.andE₁ h.andE₂.andE₁ label
  ipra_rw [← h.andE₂.andE₂.andE₂] using [subst_exponent]
  refine le_congr (congrFst e).eqSymm (.eqRefl _) ?_
  exact le_congr (paired_exponent _ _ _ _ _ _ _ _ _ _ _ _ _ _ label).eqSymm
    (.eqRefl _) (le_of_lt label)

theorem blocks_bound (p F S H J V L W : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      bounded (entry (Syn.shift V) (var 0)) (Syn.shift W))) :
    Γ ⊢[PRAAx] bounded (blocks p F S H J V L) (W * repeatedCount p J L) := by
  unfold blocks
  ipra_induct_upto L using [subst_bounded,subst_blockExpansion,subst_initial,subst_repeatedCount]
  · unfold repeatedCount
    ipra_rw [block_expansion_zero,sum_zero,mul_zero] using [subst_bounded]
    exact initial_bound _ _ _ _
  · ipra_step [ih,hi] using [subst_bounded,subst_blockExpansion,subst_initial,subst_repeatedCount]
    ipra_scope i sh Δ shifting [p,F,S,H,J,V,W]
    have last := power_bound p' F' S' H' _ (pw p' (entry J' i)) _ (h.allOpen.wk.wk.impE hi)
    ipra_rw [block_expansion_succ,repeated_count_succ,mul_add] using [subst_bounded]
    exact product_bound _ _ _ _ _ _ _ _ ih last

theorem selected_blocks_bound (p F S H M d N Q b m E U A J L : PTm n) :
    Γ ⊢[PRAAx] bounded (blocks p F S H J (selectedSeries p F S H M d N Q b m E U A L) L)
      (pw (succ d) N * repeatedCount p J L) := by
  apply blocks_bound
  ipra_enter [hi] using [subst_selectedSeries,subst_bounded,subst_entry,pw]
  ipra_rw [selected_series_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi] using [subst_bounded]
  exact coupled_series_bound _ _ _ _ _ _ _ _ _ _ _ _

#print axioms coupled_series_bound
#print axioms blocks_bound
#print axioms selected_blocks_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
