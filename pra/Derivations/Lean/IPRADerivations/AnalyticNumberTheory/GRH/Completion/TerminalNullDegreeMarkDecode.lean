import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkWeight

/-! At a target address the digits recover every exponent. Conversely, decoding a
word of the target degree and marking the resulting vector gives the address back. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingKronecker (totalDegree substitutedExponent substituted_exponent_digit
  substituted_exponent_bound)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open MinorSubst (degreeWord degree_word_of_counts degree_word_digit digitTotal digit_reconstruction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem marked_digit (d U A i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (eq : Γ ⊢[PRAAx] marked d U A ≐ readIndex d U i) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] dg (succ d) j i ≐ entry A j := by
  have h := marked_hit _ _ _ _ hi eq
  refine (congrAp2 _ (congrAp2 _ h.andE₂.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  exact substituted_exponent_digit _ _ _ _ (le_congr h.andE₁.eqSymm (.eqRefl _) (le_refl d)) hj

theorem marked_entry (d U A i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (eq : Γ ⊢[PRAAx] marked d U A ≐ readIndex d U i) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] entry (degreeCounts (succ d) i U) j ≐ entry A j := by
  have h := marked_hit _ _ _ _ hi eq
  ipra_rw [h.andE₂.eqSymm] using [subst_degreeCounts]
  exact degree_word_digit _ _ _ _ (le_congr h.andE₁.eqSymm (.eqRefl _) (le_refl d)) hj

theorem marked_word (d U A i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (eq : Γ ⊢[PRAAx] marked d U A ≐ readIndex d U i) :
    Γ ⊢[PRAAx] degreeWord d U i d := by
  have h := marked_hit _ _ _ _ hi eq
  exact degree_word_of_counts _ _ _ _ _ h.andE₂ h.andE₁ (le_refl _)

theorem mark_at_degree (d U A : PTm n) (hd : Γ ⊢[PRAAx] totalDegree A U ≐ d) :
    Γ ⊢[PRAAx] lt (substitutedExponent A (succ d) U) (pw (succ d) U) ⋏
      marked d U A ≐ readIndex d U (substitutedExponent A (succ d) U) :=
  .andI (substituted_exponent_bound _ _ _ (le_congr hd.eqSymm (.eqRefl _) (le_refl d)))
    (congrAdd (.eqRefl _) (congrMul hd (.eqRefl _)))

theorem marked_reconstruction (d U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (hd : Γ ⊢[PRAAx] digitTotal (succ d) U i ≐ d) :
    Γ ⊢[PRAAx] marked d U (degreeCounts (succ d) i U) ≐ readIndex d U i :=
  congrAdd (digit_reconstruction _ _ _ hi) (congrMul hd (.eqRefl _))

#print axioms marked_digit
#print axioms marked_entry
#print axioms marked_word
#print axioms mark_at_degree
#print axioms marked_reconstruction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
