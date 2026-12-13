import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadZetaProduct

/-! At degree f and exponent d+2 the truncated majorant is at most 1+1/T whenever f T² ≤ 2^d. Both the height h and the number L of integers retained are arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem telescope (f d h L T : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (f*T*T) (pw two d)) :
    Γ ⊢[PRAAx] le one (principal f d h L) ⋏
      le (T*(L+T+one)*total f d h L) (succ T*(L+T)*principal f d h L) := by
  ipra_binduct_upto L using [subst_total,subst_principal]
  · unfold principal total
    ipra_rw* [prod_zero]
    exact .andI (le_refl _) (by ipra_le!)
  · ipra_step [ih,hi] with [hf,ht] using [subst_total,subst_principal]
    ipra_rw [next_principal,next_total] using [subst_principal,subst_total]
    refine .andI (Common.one_le_mul _ _ ih.andE₁ ?_)
      (combine _ _ _ _ _ _ ht ih.andE₂ (row _ _ _ _ _ ht hf))
    unfold factor
    exact pw_one_le (pw_one_le (pw_one_le (by ipra_le!) _) _) _

theorem bound (f d h L T : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (f*T*T) (pw two d)) :
    Γ ⊢[PRAAx] le one (principal f d h L) ⋏
      le (T*total f d h L) (succ T*principal f d h L) := by
  have t := telescope f d h L T ht hf
  refine .andI t.andE₁ ?_
  apply Common.mul_cancel_le (le_trans ht (le_add_left T L))
  ipra_le sl t.andE₂ + 𝔞 T*𝔞 (total f d h L)

#print axioms telescope
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadZeta
