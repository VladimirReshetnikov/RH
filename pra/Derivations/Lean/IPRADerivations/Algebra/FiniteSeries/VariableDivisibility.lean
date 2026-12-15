import IPRADerivations.Algebra.FiniteSeries.UnivariateDivision
import IPRADerivations.Algebra.FiniteSeries.WordVariable

/-! # Reflect degree divisibility along evaluation at a variable -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees (letter_power_degree)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem index_divisible_of_variable (q F R S p d L u A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hu : Γ ⊢[PRAAx] lt u L)
    (fixed : Γ ⊢[PRAAx] jetScale q F (succ d) one A ≐ A)
    (div : Γ ⊢[PRAAx] degreeDivisible p F d L
      (evalJet q F R S d (wordLength d L) (wordVariable q F R S d L u) A)) :
    Γ ⊢[PRAAx] indexDivisible p F (succ d) A := by
  unfold indexDivisible
  ipra_enter [hi] with [hq,hF,hR,hu,fixed,div] using [subst_degreeDivisible,subst_evalJet,subst_jetScale,
    subst_wordLength,subst_wordVariable,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,d,L,u,A]
  have room := Common.le_of_lt_succ hi
  have w := letter_power_degree d' L' u' i hu room
  have result := degree_divisible_at div (word_index_lt _ _ _ _ w room)
  have eq := eval_word_variable q' F' R' S' d' L' u' A' i hq hF hR hu room fixed
  ipra_rw [(word_index_read _ _ _ _ w room).andE₁,eq] at result using [subst_vectorMultiple,pw]
  exact result

#print axioms index_divisible_of_variable

end LeanProofs.IPRA.Algebra.FiniteSeries
