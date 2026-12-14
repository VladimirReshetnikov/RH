import IPRADerivations.Foundations.KroneckerDegrees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetSupport

/-! A valid index records both its decoded total degree and its exact
re-encoding. The latter prevents high words from aliasing lower digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (totalDegree substitutedExponent)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeWord (T U e k : PTm n) :=
  let A := degreeCounts (succ T) e U
  substitutedExponent A (succ T) U ≐ e ⋏ totalDegree A U ≐ k
ipra_subst degreeWord [substitutedExponent,totalDegree,subst_degreeCounts]

theorem degree_word_digit (A T U i : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A U) T)
    (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] entry (degreeCounts (succ T) (substitutedExponent A (succ T) U) U) i ≐ entry A i :=
  LeanProofs.IPRA.Foundations.KroneckerDegrees.word_digit A T U i h hi

theorem degree_word_of_counts (A T U e k : PTm n)
    (address : Γ ⊢[PRAAx] substitutedExponent A (succ T) U ≐ e)
    (degree : Γ ⊢[PRAAx] totalDegree A U ≐ k) (room : Γ ⊢[PRAAx] le k T) :
    Γ ⊢[PRAAx] degreeWord T U e k :=
  LeanProofs.IPRA.Foundations.KroneckerDegrees.word_of_counts A T U e k address degree room

theorem degree_word_bound (T U e k : PTm n)
    (w : Γ ⊢[PRAAx] degreeWord T U e k) (room : Γ ⊢[PRAAx] le k T) :
    Γ ⊢[PRAAx] lt e (pw (succ T) U) :=
  LeanProofs.IPRA.Foundations.KroneckerDegrees.word_bound T U e k w room

#print axioms degree_word_digit
#print axioms degree_word_of_counts
#print axioms degree_word_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
