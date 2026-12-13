import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkAddress

/-! Pack the true total degree beside a Kronecker exponent. The packing respects multiplication even above the target degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree substitutedExponent substituted_exponent_bound
  substituted_exponent_digit mergeCounts merge_counts_total_degree merge_counts_exponent)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open MinorSubst (degree_word_of_counts digit_reconstruction radix_width)
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unmarked_bound (d U A : PTm n) :
    Γ ⊢[PRAAx] le (substitutedExponent A (succ d) U) (totalDegree A U * pw (succ d) U) := by
  have aux (i : PTm n) (hi : Γ ⊢[PRAAx] le i U) :
      Γ ⊢[PRAAx] le (substitutedExponent A (succ d) i) (totalDegree A i * pw (succ d) U) := by
    unfold substitutedExponent totalDegree
    ipra_induct_upto i using [pw,subst_ap2,subst_pairT]
    · ipra_rw [sum_zero,sum_zero,zero_mul]
      exact le_refl _
    · ipra_step [ih,hj] with [hi] using [subst_ap2,subst_pairT,pw]
      ipra_scope j sh Δ shifting [d,U,A]
      have e := exponent_body_at (Γ := Δ) A' (succ d') j
      have h := mul_le_mul_left (entry A' j)
        (pw_le_pw_exp (Common.one_le_succ d') (le_of_lt (lt_of_lt_of_le hj hi)))
      ipra_rw [sum_succ,sum_succ,e,add_mul]
      simp only [degreeBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
      exact add_le_add₂ ih h
  exact aux U (le_refl _)

def marked (d U A : PTm n) :=
  address d (pw (succ d) U) (totalDegree A U) (substitutedExponent A (succ d) U)
ipra_subst marked [totalDegree,substitutedExponent,subst_ap2,pw]

def readIndex (d U i : PTm n) := address d (pw (succ d) U) d i
ipra_subst readIndex [pw,subst_ap2]

theorem marked_merge (d U A B : PTm n) :
    Γ ⊢[PRAAx] marked d U (mergeCounts A B U) ≐ marked d U A + marked d U B := by
  unfold marked address
  ipra_rw [merge_counts_total_degree,merge_counts_exponent]
  ipra_ring

theorem marked_hit (d U A i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (eq : Γ ⊢[PRAAx] marked d U A ≐ readIndex d U i) :
    Γ ⊢[PRAAx] totalDegree A U ≐ d ⋏ substitutedExponent A (succ d) U ≐ i :=
  separated _ _ _ _ _ (unmarked_bound d U A) (lt_of_lt_of_le hi (radix_width d U)) eq

#print axioms unmarked_bound
#print axioms marked_merge
#print axioms marked_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
