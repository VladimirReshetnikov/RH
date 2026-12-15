import IPRADerivations.Foundations.KroneckerLetters
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetSupport

/-! The minor substitution code uses the ordinary Kronecker word predicate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees

abbrev degreeWord {n : ℕ} (T U e k : PTm n) := word T U e k
alias subst_degreeWord := subst_word
alias degree_word_digit := word_digit
alias degree_word_of_counts := word_of_counts
alias degree_word_bound := word_bound
alias degree_word_zero := word_zero
alias degree_word_power := word_letter
alias degree_word_add := word_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
