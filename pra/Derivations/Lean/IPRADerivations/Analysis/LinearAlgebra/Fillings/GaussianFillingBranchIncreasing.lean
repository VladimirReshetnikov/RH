import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchTransform

/-! Both choices of columns in the branching identity are strictly increasing.
Their entries are either all shifted by one or all unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowIncreasing (increasingRows increasingFrom)
open LeanProofs.IPRA.Foundations.IntervalBranch (of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianInitialSelectors (initial_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_increasing (h H : PTm n) :
    Γ ⊢[PRAAx] increasingRows (selected h H) h := by
  unfold increasingRows increasingFrom
  ipra_enter [hj,hi] using [subst_selected,subst_entry]
  ipra_scope [j,i] sh Δ shifting [h,H]
  have bound := lt_of_lt_of_le hi (le_of_lt hj)
  unfold selected
  ipra_cases lt_or_le h' H' as [drop,keep] with [hi,hj,bound]
  · ipra_rw [of_lt _ _ drop] using [subst_entry]
    exact lt_congr (tail_at bound).eqSymm (tail_at hj).eqSymm (Order.succ_le_succ hi)
  · ipra_rw [of_le _ _ keep] using [subst_entry]
    exact lt_congr (initial_at _ _ bound).eqSymm (initial_at _ _ hj).eqSymm hi

#print axioms selected_increasing

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
