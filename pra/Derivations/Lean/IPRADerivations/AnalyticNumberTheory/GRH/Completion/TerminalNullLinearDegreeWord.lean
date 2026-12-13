import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetSupport

/-! A valid index records both its decoded total degree and its exact
re-encoding. The latter prevents high words from aliasing lower digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (totalDegree substitutedExponent substituted_exponent_bound
  substituted_exponent_digit)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degreeBody degree_body_at exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeWord (T U e k : PTm n) :=
  let A := degreeCounts (succ T) e U
  substitutedExponent A (succ T) U ≐ e ⋏ totalDegree A U ≐ k
ipra_subst degreeWord [substitutedExponent,totalDegree,subst_degreeCounts]

theorem degree_word_digit (A T U i : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A U) T)
    (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] entry (degreeCounts (succ T) (substitutedExponent A (succ T) U) U) i ≐ entry A i :=
  (degree_counts_at _ _ _ _ hi).eqTrans (substituted_exponent_digit _ _ _ _ h hi)

theorem degree_word_of_counts (A T U e k : PTm n)
    (address : Γ ⊢[PRAAx] substitutedExponent A (succ T) U ≐ e)
    (degree : Γ ⊢[PRAAx] totalDegree A U ≐ k) (room : Γ ⊢[PRAAx] le k T) :
    Γ ⊢[PRAAx] degreeWord T U e k := by
  have h := le_congr degree.eqSymm (.eqRefl _) room
  ipra_rw [address.eqSymm,degree.eqSymm] using [subst_degreeWord]
  refine .andI ?_ ?_
  · refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [h] using [subst_pairT,subst_degreeCounts,substitutedExponent,totalDegree]
    exact (exponent_body_at _ _ _).eqTrans ((congrMul (degree_word_digit _ _ _ _ h hi)
      (.eqRefl _)).eqTrans (exponent_body_at _ _ _).eqSymm)
  · apply sum_congr_bounded degreeBody degreeBody
    ipra_enter [hi] with [h] using [subst_degreeCounts,substitutedExponent,totalDegree,subst_pairT]
    rw [degree_body_at,degree_body_at]
    exact degree_word_digit _ _ _ _ h hi

theorem degree_word_bound (T U e k : PTm n)
    (w : Γ ⊢[PRAAx] degreeWord T U e k) (room : Γ ⊢[PRAAx] le k T) :
    Γ ⊢[PRAAx] lt e (pw (succ T) U) :=
  lt_congr w.andE₁ (.eqRefl _) (substituted_exponent_bound _ _ _
    (le_congr w.andE₂.eqSymm (.eqRefl _) room))

#print axioms degree_word_digit
#print axioms degree_word_of_counts
#print axioms degree_word_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
