import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWord

/-! The empty word, a single variable, and the sum without a carry
preserve the encoded degree. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (zero_counts_exponent zero_counts_total_degree
  label_power_sum_as_substitution label_counts_total_degree merge_counts_total_degree
  merge_counts_exponent)
open MonomialValue (letter_range letter_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_word_zero (T U : PTm n) : Γ ⊢[PRAAx] degreeWord T U zero zero :=
  degree_word_of_counts _ _ _ _ _ (zero_counts_exponent _ _) (zero_counts_total_degree _) (zero_le _)

theorem degree_word_power (T U i : PTm n) (room : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] degreeWord T U (pw (succ T) i) one := by
  have h := letter_range i U hi
  exact degree_word_of_counts _ _ _ _ _
    ((label_power_sum_as_substitution _ _ _ _ h).eqSymm.eqTrans (letter_power _ _))
    (label_counts_total_degree _ _ _ _ h) room

theorem degree_word_add (T U e f k l : PTm n)
    (he : Γ ⊢[PRAAx] degreeWord T U e k)
    (hf : Γ ⊢[PRAAx] degreeWord T U f l)
    (room : Γ ⊢[PRAAx] le (k+l) T) :
    Γ ⊢[PRAAx] degreeWord T U (e+f) (k+l) :=
  degree_word_of_counts _ _ _ _ _
    ((merge_counts_exponent _ _ _ _).eqTrans (congrAdd he.andE₁ hf.andE₁))
    ((merge_counts_total_degree _ _ _).eqTrans (congrAdd he.andE₂ hf.andE₂)) room

#print axioms degree_word_zero
#print axioms degree_word_power
#print axioms degree_word_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
