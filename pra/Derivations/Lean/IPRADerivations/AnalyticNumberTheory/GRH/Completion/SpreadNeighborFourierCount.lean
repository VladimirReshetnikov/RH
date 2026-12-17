import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryDimension
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! A primitive recursive Fourier counter. Its output is exactly
the number of solutions of the modular system, with no extra
precision hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count_le)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evaluate (A : Program) (radius : PTm 1) (s y : PTm n) :=
  let K := words A radius s y
  readCount (fourier A radius (rate K) s y) (volume A radius s y) K

def counter (A : Program) (radius : PTm 1) : PTm 2 :=
  evaluate A radius (var 0) (var 1)

ipra_subst evaluate [subst_words,subst_volume,subst_fourier,subst_rate,subst_readCount]

theorem counter_at (A : Program) (radius : PTm 1) (s y : PTm n) :
    inst2 (counter A radius) s y = evaluate A radius s y := by
  simp only [counter,inst2,subst_evaluate,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem counter_exact (A : Program) (radius : PTm 1) (s y : PTm n) :
    Γ ⊢[PRAAx] inst2 (counter A radius) s y ≐
      inst2 (count (congruences A radius) radius A.base.size) s y := by
  rw [counter_at]
  have hv : Γ ⊢[PRAAx] le one (volume A radius s y) :=
    le_congr (pw_base_one _) (.eqRefl _) (pw_le_pw _ (le_trans Common.one_le_two (le_add_right _ _)))
  refine read_count hv ?_ (fourier_count A radius _ _ _)
  rw [count_at]
  exact count_le _ _ _

#print axioms counter_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
