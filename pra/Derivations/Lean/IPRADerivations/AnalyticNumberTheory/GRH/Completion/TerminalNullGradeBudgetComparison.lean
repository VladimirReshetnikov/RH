import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetIncidence

/-! A componentwise upper bound on the observed column counts
also bounds every weighted sum of frame prices. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def enoughAt (X Y N s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (cell (Syn.shift X) (Syn.shift s) (var 0)) (cell (Syn.shift Y) (Syn.shift s) (var 0)))
ipra_subst enoughAt [Syn.subst_shift,Syn.shift_subst]

def enough (X Y Q N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ enoughAt (Syn.shift X) (Syn.shift Y) (Syn.shift N) (var 0))
ipra_subst enough [Syn.subst_shift,Syn.shift_subst]

theorem row_compare (R X Y N s : PTm n) (h : Γ ⊢[PRAAx] enoughAt X Y N s) :
    Γ ⊢[PRAAx] le (inst2 (oB heightMatrix) s (pairT N (pairT R X)))
      (inst2 (oB heightMatrix) s (pairT N (pairT R Y))) := by
  refine le_congr (oB_at heightMatrix s N _).eqSymm (oB_at heightMatrix s N _).eqSymm ?_
  apply sum_le_params
  ipra_enter [hi]
  exact le_congr (height_at _ _ _ _).eqSymm (height_at _ _ _ _).eqSymm
    (mul_le_mul_left _ (h.allOpen.wk.impE hi))

theorem compare_counts (R X Y Q N : PTm n) (h : Γ ⊢[PRAAx] enough X Y Q N) :
    Γ ⊢[PRAAx] le (weighted R X Q N) (weighted R Y Q N) := by
  apply sum_le_params
  ipra_enter [hs]
  exact row_compare _ _ _ _ _ (h.allOpen.wk.impE hs)

theorem enough_refl (X Q N : PTm n) : Γ ⊢[PRAAx] enough X X Q N := by
  unfold enough enoughAt
  ipra_enter [_hs,_hh] using [subst_cell]
  exact le_refl _

#print axioms row_compare
#print axioms compare_counts
#print axioms enough_refl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
