import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffList

/-! Each powered block appends independent choices. For equal list sizes the exponent of the common size is the total number of occurrences. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count_power (p F S H P k : PTm n) :
    Γ ⊢[PRAAx] count (power p F S H P k) ≐ pw (count P) k := by
  ipra_induct k using [subst_count,subst_power]
  · ipra_rw [power_zero,pw_zero] using [subst_count]
    exact count_make _ _ _
  · ipra_step [ih] using [subst_count,subst_power]
    ipra_rw [power_succ,product_count,ih,pw_succ] using [subst_count]

theorem repeated_count_succ (p J i : PTm n) :
    Γ ⊢[PRAAx] repeatedCount p J (succ i) ≐ repeatedCount p J i + pw p (entry J i) :=
  (sum_succ _ _ _).eqTrans (congrAdd (.eqRefl _) (repeated_body_at _ _ _))

theorem block_count (p F S H P J V L W : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      count (entry (Syn.shift V) (var 0)) ≐ Syn.shift W)) :
    Γ ⊢[PRAAx] count (blockExpansion p F S H P J V L) ≐ count P * pw W (repeatedCount p J L) := by
  ipra_induct_upto L using [subst_count,subst_blockExpansion,subst_repeatedCount]
  · unfold repeatedCount
    ipra_rw [block_expansion_zero,sum_zero,pw_zero,Common.mul_one_right] using [subst_count]
  · ipra_step [ih,hi] using [subst_count,subst_blockExpansion,subst_repeatedCount]
    have width := h.allOpen.wk.wk.impE hi
    ipra_rw [block_expansion_succ,product_count,count_power,ih,width,repeated_count_succ,pw_add]
      using [subst_count]
    exact mul_assoc _ _ _

#print axioms count_power
#print axioms repeated_count_succ
#print axioms block_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
